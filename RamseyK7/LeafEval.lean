import RamseyK7.Aut2048
import Mathlib.Data.Finset.Sum

/-!
# Verified 56-Bit Kronecker Leaf Evaluator & L4 Orbit-Tree Soundness (`LeafEval`)

Proves end-to-end exact mathematical soundness of the pure-kernel `KernelCore` evaluators:
1. 56-bit Kronecker monomial packing (`monomNat a b = 1 <<< (56 * (22 * a + b))`) and exact
   coefficient recovery `coeff_eq_of_packed_eq` via `lane_of_sum 56 484` (since `2048^5 = 2^55 < 2^56`).
2. Fused vertex evaluator `evalLeafVertexMode` for all 4 modes (`0=RedW`, `1=BlueW`, `2=RedF`, `3=BlueF`).
3. Full leaf evaluators `evalLeafMode` (including `useCoset` ×2 `flipCoset` pairing) and
   Level-4 orbit-reduced `evalLeafL4Mode`.
4. L2/L1/L0 orbit-tree stitching (`evalL2NodeL4`, `evalL2ChunkL4`, `evalL2ChunkL4_append`,
   `sumL2_eq_of_L1_cert`, `sumL1_eq_of_L0_cert`).
5. 5-level `O^-(10,2)` orbit-tree evaluator `evalO10TreeN` for `R_0` and `B_0`.
-/

namespace RamseyK7

set_option exponentiation.threshold 4096

open Finset BigOperators

/-! ### Part 1: 56-Bit Kronecker Monomial Packing (`BITS = 56, STRIDE = 22`) -/

lemma monomNat_eq_pow (a b : Nat) : monomNat a b = 2 ^ (56 * (22 * a + b)) := by
  unfold monomNat; rw [Nat.shiftLeft_eq, one_mul]

lemma monomNat_add (a1 b1 a2 b2 : Nat) :
    monomNat (a1 + a2) (b1 + b2) = monomNat a1 b1 * monomNat a2 b2 := by
  simp only [monomNat_eq_pow, ← pow_add]
  congr 1; ring

lemma shl_56_eq_mul_monomNat (c a b : Nat) :
    c <<< (56 * (22 * a + b)) = c * monomNat a b := by
  rw [monomNat_eq_pow, Nat.shiftLeft_eq]

/-- Recover exact coefficient counts `c (a, b)` from a 56-bit Kronecker-packed `Nat` identity! -/
theorem coeff_eq_of_packed_eq (c1 c2 : Nat → Nat → Nat)
    (h1 : ∀ a < 22, ∀ b < 22, c1 a b < 2 ^ 56)
    (h2 : ∀ a < 22, ∀ b < 22, c2 a b < 2 ^ 56)
    (heq : (∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, c1 a b * monomNat a b) =
           (∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, c2 a b * monomNat a b)) :
    ∀ a < 22, ∀ b < 22, c1 a b = c2 a b := by
  let f1 : Nat → Nat := fun k => c1 (k / 22) (k % 22)
  let f2 : Nat → Nat := fun k => c2 (k / 22) (k % 22)
  have hf1 : ∀ k < 484, f1 k < 2 ^ 56 := fun k hk => h1 (k / 22) (by omega) (k % 22) (by omega)
  have hf2 : ∀ k < 484, f2 k < 2 ^ 56 := fun k hk => h2 (k / 22) (by omega) (k % 22) (by omega)
  have hsum : ∀ (c : Nat → Nat → Nat),
      (∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, c a b * monomNat a b) =
      ∑ k ∈ Finset.range 484, c (k / 22) (k % 22) * 2 ^ (56 * k) := by
    intro c
    simp_rw [monomNat_eq_pow]
    let e : (Fin 22 × Fin 22) ≃ Fin 484 :=
      { toFun := fun p => ⟨22 * p.1.val + p.2.val, by omega⟩
        invFun := fun k => (⟨k.val / 22, by omega⟩, ⟨k.val % 22, by omega⟩)
        left_inv := fun p => by ext <;> dsimp <;> omega
        right_inv := fun k => by ext; dsimp; omega }
    rw [← Fin.sum_univ_eq_sum_range (n := 484)]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro a _
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro b _
    have hdiv : (22 * a.val + b.val) / 22 = a.val := by omega
    have hmod : (22 * a.val + b.val) % 22 = b.val := by omega
    simp [e, hdiv, hmod]
  rw [hsum c1, hsum c2] at heq
  have hl1 := (lane_of_sum 56 484 f1 hf1).2
  have hl2 := (lane_of_sum 56 484 f2 hf2).2
  intro a ha b hb
  have hk : 22 * a + b < 484 := by omega
  have hlane := congrArg (lane 56 (22 * a + b)) heq
  rw [hl1 _ hk, hl2 _ hk] at hlane
  have hdiv : (22 * a + b) / 22 = a := by omega
  have hmod : (22 * a + b) % 22 = b := by omega
  simpa [f1, f2, hdiv, hmod] using hlane

/-! ### Part 2: Unified Mode Specifications (`0=RedW`, `1=BlueW`, `2=RedF`, `3=BlueF`) -/

def edgeTypeBlueNoF (u v : Fin 2048) : Nat :=
  if edgeTypeBlue u v == 2 then 0 else edgeTypeBlue u v

lemma edgeTypeBlueNoF_symm (u v : Fin 2048) : edgeTypeBlueNoF u v = edgeTypeBlueNoF v u := by
  unfold edgeTypeBlueNoF; rw [edgeTypeBlue_symm]

lemma edgeTypeBlue_lt4 (u v : Fin 2048) : edgeTypeBlue u v < 4 := by
  unfold edgeTypeBlue
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega

lemma edgeTypeRedNoF_lt4 (u v : Fin 2048) : edgeTypeRedNoF u v < 4 := by
  unfold edgeTypeRedNoF
  have hlt := edgeTypeRed_lt4 u v
  split_ifs <;> omega

lemma edgeTypeBlueNoF_lt4 (u v : Fin 2048) : edgeTypeBlueNoF u v < 4 := by
  unfold edgeTypeBlueNoF
  have hlt := edgeTypeBlue_lt4 u v
  split_ifs <;> omega

def modeT (mode : Nat) : Fin 2048 → Fin 2048 → Nat :=
  match mode with
  | 0 => edgeTypeRedNoF
  | 1 => edgeTypeBlueNoF
  | 2 => edgeTypeRed
  | _ => edgeTypeBlue

def modeHasM2 (mode : Nat) : Bool := decide (mode ≥ 2)

def modeM1 (mode : Nat) : Fin 2048 → Nat :=
  match mode with
  | 0 => rm1
  | 1 => bm1
  | 2 => rm1
  | _ => bm1

def modeM2 (mode : Nat) : Fin 2048 → Nat :=
  match mode with
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | 2 => rm2
  | _ => bm2

def modeM3 (_mode : Nat) : Fin 2048 → Nat := rm3

def modeMA (mode : Nat) : Fin 2048 → Nat :=
  match mode with
  | 0 => rm13
  | 1 => bm13
  | 2 => rmA
  | _ => bmA

def modeMAN (mode : Nat) : Nat → Nat :=
  match mode with
  | 0 => rm13N
  | 1 => bm13N
  | 2 => rmAN
  | _ => bmAN

lemma modeMAN_eq (mode : Nat) (u : Fin 2048) : modeMAN mode u.val = modeMA mode u := by
  match mode with
  | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl

lemma modeT_symm (mode : Nat) (u v : Fin 2048) : modeT mode u v = modeT mode v u := by
  match mode with
  | 0 => exact edgeTypeRedNoF_symm u v
  | 1 => exact edgeTypeBlueNoF_symm u v
  | 2 => exact edgeTypeRed_symm u v
  | _ + 3 => exact edgeTypeBlue_symm u v

lemma modeT_lt4 (mode : Nat) (u v : Fin 2048) : modeT mode u v < 4 := by
  match mode with
  | 0 => exact edgeTypeRedNoF_lt4 u v
  | 1 => exact edgeTypeBlueNoF_lt4 u v
  | 2 => exact edgeTypeRed_lt4 u v
  | _ + 3 => exact edgeTypeBlue_lt4 u v

lemma testBit_modeM1 (mode : Nat) (u v : Fin 2048) :
    (modeM1 mode u).testBit v.val = decide (modeT mode u v = 1) := by
  match mode with
  | 0 =>
    change (rm1 u).testBit v.val = decide (edgeTypeRedNoF u v = 1)
    rw [testBit_rm1]; unfold edgeTypeRedNoF
    have hlt := edgeTypeRed_lt4 u v
    match h : edgeTypeRed u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 1 =>
    change (bm1 u).testBit v.val = decide (edgeTypeBlueNoF u v = 1)
    rw [testBit_bm1]; unfold edgeTypeBlueNoF
    have hlt := edgeTypeBlue_lt4 u v
    match h : edgeTypeBlue u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 2 => exact testBit_rm1 u v
  | _ + 3 => exact testBit_bm1 u v

lemma testBit_modeM2 (mode : Nat) (u v : Fin 2048) :
    (if modeHasM2 mode then modeM2 mode u else 0).testBit v.val = decide (modeT mode u v = 2) := by
  match mode with
  | 0 =>
    change (0 : Nat).testBit v.val = decide (edgeTypeRedNoF u v = 2)
    rw [Nat.zero_testBit]; unfold edgeTypeRedNoF
    have hlt := edgeTypeRed_lt4 u v
    match h : edgeTypeRed u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 1 =>
    change (0 : Nat).testBit v.val = decide (edgeTypeBlueNoF u v = 2)
    rw [Nat.zero_testBit]; unfold edgeTypeBlueNoF
    have hlt := edgeTypeBlue_lt4 u v
    match h : edgeTypeBlue u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 2 => exact testBit_rm2 u v
  | _ + 3 => exact testBit_bm2 u v

lemma testBit_modeM2_rm2 (mode : Nat) (u v : Fin 2048) :
    (if modeHasM2 mode then rm2 u else 0).testBit v.val = decide (modeT mode u v = 2) := by
  have h := testBit_modeM2 mode u v
  match mode with
  | 0 => exact h | 1 => exact h | 2 => exact h | _ + 3 => exact h

lemma testBit_modeM3 (mode : Nat) (u v : Fin 2048) :
    (modeM3 mode u).testBit v.val = decide (modeT mode u v = 3) := by
  match mode with
  | 0 =>
    change (rm3 u).testBit v.val = decide (edgeTypeRedNoF u v = 3)
    rw [testBit_rm3]; unfold edgeTypeRedNoF
    have hlt := edgeTypeRed_lt4 u v
    match h : edgeTypeRed u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 1 =>
    change (bm3 u).testBit v.val = decide (edgeTypeBlueNoF u v = 3)
    rw [testBit_bm3]; unfold edgeTypeBlueNoF
    have hlt := edgeTypeBlue_lt4 u v
    match h : edgeTypeBlue u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 2 => exact testBit_rm3 u v
  | _ + 3 => exact testBit_bm3 u v

lemma testBit_modeMA (mode : Nat) (u v : Fin 2048) :
    (modeMA mode u).testBit v.val = decide (modeT mode u v ≠ 0) := by
  match mode with
  | 0 =>
    change (rm13 u).testBit v.val = decide (edgeTypeRedNoF u v ≠ 0)
    rw [testBit_rm13]; unfold edgeTypeRedNoF
    have hlt := edgeTypeRed_lt4 u v
    match h : edgeTypeRed u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 1 =>
    change (bm13 u).testBit v.val = decide (edgeTypeBlueNoF u v ≠ 0)
    rw [testBit_bm13]; unfold edgeTypeBlueNoF
    have hlt := edgeTypeBlue_lt4 u v
    match h : edgeTypeBlue u v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
  | 2 => exact testBit_rmA u v
  | _ + 3 => exact testBit_bmA u v

def IsModeAut (mode : Nat) (g : Fin 2048 → Fin 2048) : Prop :=
  Function.Bijective g ∧ ∀ u v : Fin 2048, modeT mode (g u) (g v) = modeT mode u v

lemma IsModeAut.id (mode : Nat) : IsModeAut mode id :=
  ⟨Function.bijective_id, fun _ _ => rfl⟩

lemma IsModeAut.comp {mode : Nat} {f g : Fin 2048 → Fin 2048}
    (hf : IsModeAut mode f) (hg : IsModeAut mode g) : IsModeAut mode (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun u v => by simp [hf.2, hg.2]⟩

lemma IsAut2048.toModeAut {g : Fin 2048 → Fin 2048} (hg : IsAut2048 g) (mode : Nat) :
    IsModeAut mode g := by
  refine ⟨hg.1, fun u v => ?_⟩
  match mode with
  | 0 => exact hg.toRedW.2 u v
  | 1 => change edgeTypeBlueNoF (g u) (g v) = edgeTypeBlueNoF u v
         unfold edgeTypeBlueNoF edgeTypeBlue; rw [hg.2 u v]
  | 2 => exact hg.2 u v
  | _ + 3 => change edgeTypeBlue (g u) (g v) = edgeTypeBlue u v
             unfold edgeTypeBlue; rw [hg.2 u v]

lemma IsAutRedW.toModeAut0 {g : Fin 2048 → Fin 2048} (hg : IsAutRedW g) :
    IsModeAut 0 g := hg

lemma IsModeAut.applyWordFin {mode : Nat} (primFin : Nat → Fin 2048 → Fin 2048)
    (hprim : ∀ idx, IsModeAut mode (primFin idx)) (w : List Nat) :
    IsModeAut mode (RamseyK7.applyWordFin primFin w) := by
  induction w with
  | nil => exact IsModeAut.id mode
  | cons idx rest ih =>
    have heq : RamseyK7.applyWordFin primFin (idx :: rest) = primFin idx ∘ RamseyK7.applyWordFin primFin rest := by
      funext u; rfl
    rw [heq]; exact (hprim idx).comp ih

lemma IsModeAut.testBit_modeMA {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (u v : Fin 2048) :
    (modeMA mode (g u)).testBit (g v).val = (modeMA mode u).testBit v.val := by
  rw [RamseyK7.testBit_modeMA, RamseyK7.testBit_modeMA, hg.2]

private lemma modeT_inv_eq {mode : Nat} {g : Fin 2048 → Fin 2048} (hg : IsModeAut mode g)
    {x y : Fin 2048} (hxy : g x = y) (u : Fin 2048) :
    modeT mode y (g u) = modeT mode x u := by
  rw [← hxy, hg.2]

private lemma modeMA_inv_eq {mode : Nat} {g : Fin 2048 → Fin 2048} (hg : IsModeAut mode g)
    {x y : Fin 2048} (hxy : g x = y) (v : Fin 2048) :
    (modeMA mode y).testBit (g v).val = (modeMA mode x).testBit v.val := by
  rw [← hxy, hg.testBit_modeMA]

/-! ### Part 3: Reference Leaf Sums & Soundness of `evalLeafVertexMode` -/

/-- Count how many of `v0, v1, v2, v3, v4` have `T vi u = 2` (first) and `= 3` (second). -/
@[inline] def degQR5 (T : Fin 2048 → Fin 2048 → Nat) (v0 v1 v2 v3 v4 u : Fin 2048) : Nat × Nat :=
  let t0 := T v0 u; let t1 := T v1 u; let t2 := T v2 u; let t3 := T v3 u; let t4 := T v4 u
  let q := (if t0 == 2 then 1 else 0) + (if t1 == 2 then 1 else 0) + (if t2 == 2 then 1 else 0) +
           (if t3 == 2 then 1 else 0) + (if t4 == 2 then 1 else 0)
  let r := (if t0 == 3 then 1 else 0) + (if t1 == 3 then 1 else 0) + (if t2 == 3 then 1 else 0) +
           (if t3 == 3 then 1 else 0) + (if t4 == 3 then 1 else 0)
  (q, r)

/-- Count type-2 and type-3 edges among the 10 pairs of `(v0, v1, v2, v3, v4)`. -/
def baseQR5 (T : Fin 2048 → Fin 2048 → Nat) (v0 v1 v2 v3 v4 : Fin 2048) : Nat × Nat :=
  let pairs := [(v0, v1), (v0, v2), (v0, v3), (v0, v4), (v1, v2),
                (v1, v3), (v1, v4), (v2, v3), (v2, v4), (v3, v4)]
  pairs.foldl (fun (q, r) (a, b) =>
    let t := T a b
    (q + (if t == 2 then 1 else 0), r + (if t == 3 then 1 else 0))) (0, 0)

/-- Exact mathematical 1-vertex inner sum at a 5-vertex leaf `(v0..v4)`. -/
def leafVertexSum (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat) (u : Fin 2048) : Nat :=
  let T := modeT mode
  let (qu, ru) := degQR5 T v0 v1 v2 v3 v4 u
  ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => nbMask.testBit v.val = true),
    if T u v = 0 then 0
    else
      let (qv, rv) := degQR5 T v0 v1 v2 v3 v4 v
      monomNat (qu + qv + if T u v = 2 then 1 else 0)
               (ru + rv + if T u v = 3 then 1 else 0)

/-- Exact mathematical packed Kronecker sum over all `(u, v) ∈ nbMask × nbMask` at leaf `(v0..v4)`. -/
def leafTarget (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat) : Nat :=
  let T := modeT mode
  let (qb, rb) := baseQR5 T v0 v1 v2 v3 v4
  ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true),
    ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => nbMask.testBit v.val = true),
      if T u v = 0 then 0
      else
        let (qu, ru) := degQR5 T v0 v1 v2 v3 v4 u
        let (qv, rv) := degQR5 T v0 v1 v2 v3 v4 v
        monomNat (qb + qu + qv + if T u v = 2 then 1 else 0)
                 (rb + ru + rv + if T u v = 3 then 1 else 0)

lemma leafTarget_eq_sum_vertex (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat) :
    leafTarget mode v0 v1 v2 v3 v4 nbMask =
      (∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true),
        leafVertexSum mode v0 v1 v2 v3 v4 nbMask u) *
      monomNat (baseQR5 (modeT mode) v0 v1 v2 v3 v4).1 (baseQR5 (modeT mode) v0 v1 v2 v3 v4).2 := by
  unfold leafTarget leafVertexSum
  dsimp only
  set qb := (baseQR5 (modeT mode) v0 v1 v2 v3 v4).1
  set rb := (baseQR5 (modeT mode) v0 v1 v2 v3 v4).2
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v _
  by_cases h0 : modeT mode u v = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    rcases degQR5 (modeT mode) v0 v1 v2 v3 v4 u with ⟨qu, ru⟩
    rcases degQR5 (modeT mode) v0 v1 v2 v3 v4 v with ⟨qv, rv⟩
    dsimp only
    rw [mul_comm, ← monomNat_add]
    congr 1 <;> omega

private lemma degQR5_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 v2 v3 v4 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0))
    (h2 : g v2 = v2) (h3 : g v3 = v3) (h4 : g v4 = v4) (u : Fin 2048) :
    degQR5 (modeT mode) v0 v1 v2 v3 v4 (g u) = degQR5 (modeT mode) v0 v1 v2 v3 v4 u := by
  unfold degQR5
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [modeT_inv_eq hg h0 u, modeT_inv_eq hg h1 u, modeT_inv_eq hg h2 u,
               modeT_inv_eq hg h3 u, modeT_inv_eq hg h4 u]
  · simp only [modeT_inv_eq hg h1 u, modeT_inv_eq hg h0 u, modeT_inv_eq hg h2 u,
               modeT_inv_eq hg h3 u, modeT_inv_eq hg h4 u]
    ext <;> dsimp <;> omega

lemma leafVertexSum_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0))
    (h2 : g v2 = v2) (h3 : g v3 = v3) (h4 : g v4 = v4)
    (hnb : ∀ v : Fin 2048, nbMask.testBit (g v).val = nbMask.testBit v.val) (u : Fin 2048) :
    leafVertexSum mode v0 v1 v2 v3 v4 nbMask (g u) =
      leafVertexSum mode v0 v1 v2 v3 v4 nbMask u := by
  simp only [leafVertexSum]
  rw [degQR5_invariant hg v0 v1 v2 v3 v4 h01 h2 h3 h4 u]
  let e : Fin 2048 ≃ Fin 2048 := Equiv.ofBijective g hg.1
  symm
  apply Finset.sum_nbij (fun v => g v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hnb v, hv]
  · intro a _ b _ hab; exact hg.1.1 hab
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨x, rfl⟩ := hg.1.2 y
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
  · intro v _
    rw [hg.2 u v, degQR5_invariant hg v0 v1 v2 v3 v4 h01 h2 h3 h4 v]

private lemma insertBucket_spec (q r : Nat) (bit : Nat) (bs : List ((Nat × Nat) × Nat))
    (hnd : (bs.map Prod.fst).Nodup) :
    ((insertBucket q r bit bs).map Prod.fst).Nodup ∧
    ∀ k : Nat × Nat,
      (((insertBucket q r bit bs).filter (fun p => p.1 == k)).map Prod.snd).foldl (· ||| ·) 0 =
      ((bs.filter (fun p => p.1 == k)).map Prod.snd).foldl (· ||| ·) 0 |||
        (if k = (q, r) then bit else 0) := by
  induction bs with
  | nil =>
    refine ⟨by simp [insertBucket], fun k => ?_⟩
    unfold insertBucket
    by_cases hk : k = (q, r)
    · subst hk; simp
    · have hne : ((q, r) == k) = false := beq_false_of_ne (Ne.symm hk)
      simp [hk, hne]
  | cons p rest ih =>
    rcases p with ⟨kp, mp⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotmem, hnd_rest⟩ := hnd
    unfold insertBucket
    by_cases hkp : (kp.1 == q && kp.2 == r) = true
    · simp only [hkp, ↓reduceIte]
      have hkeq : kp = (q, r) := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hkp
        exact Prod.ext hkp.1 hkp.2
      refine ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hnotmem, hnd_rest⟩, fun k => ?_⟩
      have hrest_empty : rest.filter (fun x => x.1 == kp) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp only [beq_iff_eq]
        intro hxe; apply hnotmem; rw [← hxe]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      by_cases hk : k = (q, r)
      · subst hk; rw [hkeq] at hrest_empty ⊢
        simp [hrest_empty]
      · have hne : (kp == k) = false := beq_false_of_ne (by rw [hkeq]; exact Ne.symm hk)
        simp [hk, hne]
    · simp only [hkp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hnd_ins, hmask_ins⟩ := ih hnd_rest
      have hkp_ne : kp ≠ (q, r) := by
        intro heq; apply hkp; subst heq; simp
      have hnotmem' : kp ∉ (insertBucket q r bit rest).map Prod.fst := by
        have hmem_ins : ∀ (l : List ((Nat × Nat) × Nat)), ∀ x ∈ (insertBucket q r bit l).map Prod.fst,
            x = (q, r) ∨ x ∈ l.map Prod.fst := by
          intro l
          induction l with
          | nil => intro x hx; simp [insertBucket] at hx; exact Or.inl hx
          | cons y ys ihy =>
            intro x hx; unfold insertBucket at hx
            split_ifs at hx
            · simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hx')
            · simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inl rfl)
              · rcases ihy x hx' with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inr h2)
        intro hmem; rcases hmem_ins rest kp hmem with h1 | h2
        · exact hkp_ne h1
        · exact hnotmem h2
      refine ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hnotmem', hnd_ins⟩, fun k => ?_⟩
      by_cases hkeq : kp = k
      · subst hkeq
        have hrest_empty : rest.filter (fun x => x.1 == kp) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp only [beq_iff_eq]; intro hxe; apply hnotmem; rw [← hxe]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        have hins_empty : (insertBucket q r bit rest).filter (fun x => x.1 == kp) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp only [beq_iff_eq]; intro hxe; apply hnotmem'; rw [← hxe]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        simp [hkp_ne, hrest_empty, hins_empty]
      · have hne : (kp == k) = false := beq_false_of_ne hkeq
        simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
        exact hmask_ins k

private lemma filter_unique_of_nodup (bs : List ((Nat × Nat) × Nat))
    (hnd : (bs.map Prod.fst).Nodup) (k : Nat × Nat) (m : Nat) (hmem : (k, m) ∈ bs) :
    bs.filter (fun p => p.1 == k) = [(k, m)] := by
  induction bs with
  | nil => simp at hmem
  | cons x xs ihx =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hxs
    · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
      congr 1; rw [List.filter_eq_nil_iff]
      intro y hy; simp only [beq_iff_eq]; intro hyk
      apply hnd.1; rw [← hyk]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
    · have hne : (x.1 == k) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(k, m), hxs, rfl⟩))
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ihx hnd.2 hxs

private lemma add_ite_zero (acc c w : Nat) : (if c == 0 then acc else acc + c * w) = acc + c * w := by
  cases c <;> simp

private lemma pop2048_zero : pop2048 0 = 0 := by
  rw [pop2048_eq, Finset.card_eq_zero]
  ext i; simp

private lemma evalLeafBucketStep_eq (u1 u2 u3 : Nat) (hasM2 : Bool) (qu ru acc : Nat)
    (p : (Nat × Nat) × Nat) :
    evalLeafBucketStep u1 (if hasM2 then u2 else 0) u3 hasM2 qu ru acc p =
      acc + (pop2048 (p.2 &&& u1) * monomNat (qu + p.1.1) (ru + p.1.2) +
             pop2048 (p.2 &&& (if hasM2 then u2 else 0)) * monomNat (qu + p.1.1 + 1) (ru + p.1.2) +
             pop2048 (p.2 &&& u3) * monomNat (qu + p.1.1) (ru + p.1.2 + 1)) := by
  rcases p with ⟨⟨qv, rv⟩, bmask⟩
  unfold evalLeafBucketStep
  simp only [bindNat_eq, shl_56_eq_mul_monomNat]
  cases hasM2
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Nat.and_zero, pop2048_zero, zero_mul, add_zero]
    generalize pop2048 (bmask &&& u1) = c1
    generalize pop2048 (bmask &&& u3) = c3
    generalize monomNat (qu + qv) (ru + rv) = w1
    generalize monomNat (qu + qv) (ru + rv + 1) = w3
    rw [add_ite_zero, add_ite_zero, Nat.add_assoc]
  · rw [if_pos rfl, if_pos rfl]
    generalize pop2048 (bmask &&& u1) = c1
    generalize pop2048 (bmask &&& u2) = c2
    generalize pop2048 (bmask &&& u3) = c3
    generalize monomNat (qu + qv) (ru + rv) = w1
    generalize monomNat (qu + qv + 1) (ru + rv) = w2
    generalize monomNat (qu + qv) (ru + rv + 1) = w3
    rw [add_ite_zero, add_ite_zero, add_ite_zero, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (c1 * w1)]

private lemma pop2048_eq_card_filter (m : Nat) (S : Finset (Fin 2048))
    (P : Fin 2048 → Prop) [DecidablePred P]
    (h : ∀ v : Fin 2048, m.testBit v.val = true ↔ v ∈ S ∧ P v) :
    pop2048 m = (S.filter P).card := by
  rw [pop2048_eq]
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h v]

private lemma foldl_add_step {α : Type} (step : Nat → α → Nat) (g : α → Nat)
    (hstep : ∀ acc x, step acc x = acc + g x) (l : List α) (init : Nat) :
    l.foldl step init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, hstep, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

lemma evalLeafVertexMode_eq_fold (mode : Nat) (bs : List ((Nat × Nat) × Nat)) (u : Fin 2048) (qu ru : Nat) :
    evalLeafVertexMode mode bs u.val qu ru =
      bs.foldl (evalLeafBucketStep (modeM1 mode u) (if modeHasM2 mode then modeM2 mode u else 0)
        (modeM3 mode u) (modeHasM2 mode) qu ru) 0 := by
  match mode with
  | 0 =>
    unfold evalLeafVertexMode modeM1 modeM2 modeM3 modeHasM2 rm1 rm1N rm3 rm3N wMaskN
    simp only [bindNat_eq]; rfl
  | 1 =>
    unfold evalLeafVertexMode modeM1 modeM2 modeM3 modeHasM2 bm1 bm1N rm3 rm3N wMaskN fMaskN
    simp only [bindNat_eq]; rfl
  | 2 =>
    unfold evalLeafVertexMode modeM1 modeM2 modeM3 modeHasM2 rm1 rm1N rm2 rm2N rm3 rm3N wMaskN fMaskN
    simp only [bindNat_eq]; rfl
  | _ + 3 =>
    unfold evalLeafVertexMode modeM1 modeM2 modeM3 modeHasM2 bm1 bm1N bm2 bm2N rm2 rm2N rm3 rm3N wMaskN fMaskN
    simp only [bindNat_eq]; rfl

private lemma evalLeafBucket_eq_sum (mode : Nat) (deg : Fin 2048 → Nat × Nat) (S : Finset (Fin 2048))
    (k : Nat × Nat) (bmask : Nat)
    (hmask : ∀ v : Fin 2048, bmask.testBit v.val = true ↔ (v ∈ S ∧ deg v = k))
    (u : Fin 2048) (qu ru : Nat) :
    pop2048 (bmask &&& modeM1 mode u) * monomNat (qu + k.1) (ru + k.2) +
    pop2048 (bmask &&& (if modeHasM2 mode = true then modeM2 mode u else 0)) * monomNat (qu + k.1 + 1) (ru + k.2) +
    pop2048 (bmask &&& modeM3 mode u) * monomNat (qu + k.1) (ru + k.2 + 1) =
    ∑ v ∈ S.filter (fun v => deg v = k),
      if modeT mode u v = 0 then 0
      else
        let (qv, rv) := deg v
        monomNat (qu + qv + if modeT mode u v = 2 then 1 else 0)
                 (ru + rv + if modeT mode u v = 3 then 1 else 0) := by
  have hterm : ∀ (c : Nat) (mm : Nat) (hmm : ∀ v, mm.testBit v.val = decide (modeT mode u v = c)) (w : Nat),
      pop2048 (bmask &&& mm) * w =
      ∑ v ∈ S.filter (fun v => deg v = k), if modeT mode u v = c then w else 0 := by
    intro c mm hmm w
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    apply congrArg (· * w)
    exact pop2048_eq_card_filter (bmask &&& mm) (S.filter (fun v => deg v = k)) (fun v => modeT mode u v = c) (fun v => by
      simp only [Finset.mem_filter, Nat.testBit_and, Bool.and_eq_true,
        hmask v, hmm v, decide_eq_true_eq])
  rw [hterm 1 (modeM1 mode u) (testBit_modeM1 mode u),
      hterm 2 (if modeHasM2 mode = true then modeM2 mode u else 0) (testBit_modeM2 mode u),
      hterm 3 (modeM3 mode u) (testBit_modeM3 mode u)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hdeg : deg v = k := (Finset.mem_filter.mp hv).2
  rw [hdeg]
  have hlt := modeT_lt4 mode u v
  rcases k with ⟨qv, rv⟩
  dsimp only
  match h : modeT mode u v with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | _ + 4 => omega

lemma evalLeafVertexMode_eq_sum (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat)
    (bs : List ((Nat × Nat) × Nat)) (hbs_nd : (bs.map Prod.fst).Nodup)
    (hbs_mask : ∀ (k : Nat × Nat) (m : Nat), (k, m) ∈ bs →
      ∀ v : Fin 2048, m.testBit v.val = true ↔ (nbMask.testBit v.val = true ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k))
    (hbs_cov : ∀ v : Fin 2048, nbMask.testBit v.val = true → ∃ m, (degQR5 (modeT mode) v0 v1 v2 v3 v4 v, m) ∈ bs)
    (u : Fin 2048) :
    evalLeafVertexMode mode bs u.val
      (degQR5 (modeT mode) v0 v1 v2 v3 v4 u).1 (degQR5 (modeT mode) v0 v1 v2 v3 v4 u).2 =
    leafVertexSum mode v0 v1 v2 v3 v4 nbMask u := by
  set S := Finset.univ.filter (fun v : Fin 2048 => nbMask.testBit v.val = true)
  set deg := degQR5 (modeT mode) v0 v1 v2 v3 v4
  set qu := (deg u).1; set ru := (deg u).2
  rw [evalLeafVertexMode_eq_fold]
  have hfold := foldl_add_step
    (evalLeafBucketStep (modeM1 mode u) (if modeHasM2 mode then modeM2 mode u else 0) (modeM3 mode u) (modeHasM2 mode) qu ru)
    (fun p =>
      pop2048 (p.2 &&& modeM1 mode u) * monomNat (qu + p.1.1) (ru + p.1.2) +
      pop2048 (p.2 &&& (if modeHasM2 mode = true then modeM2 mode u else 0)) * monomNat (qu + p.1.1 + 1) (ru + p.1.2) +
      pop2048 (p.2 &&& modeM3 mode u) * monomNat (qu + p.1.1) (ru + p.1.2 + 1))
    (fun acc p => evalLeafBucketStep_eq (modeM1 mode u) (modeM2 mode u) (modeM3 mode u) (modeHasM2 mode) qu ru acc p)
    bs 0
  rw [hfold, zero_add]
  have hmap_sum : (bs.map (fun p =>
        pop2048 (p.2 &&& modeM1 mode u) * monomNat (qu + p.1.1) (ru + p.1.2) +
        pop2048 (p.2 &&& (if modeHasM2 mode = true then modeM2 mode u else 0)) * monomNat (qu + p.1.1 + 1) (ru + p.1.2) +
        pop2048 (p.2 &&& modeM3 mode u) * monomNat (qu + p.1.1) (ru + p.1.2 + 1))).sum =
      ∑ k ∈ (bs.map Prod.fst).toFinset,
        ∑ v ∈ S.filter (fun v => deg v = k),
          if modeT mode u v = 0 then 0
          else
            let (qv, rv) := deg v
            monomNat (qu + qv + if modeT mode u v = 2 then 1 else 0)
                     (ru + rv + if modeT mode u v = 3 then 1 else 0) := by
    rw [List.sum_toFinset _ hbs_nd, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro p hp
    dsimp only [Function.comp_apply]
    have hpm : ∀ v : Fin 2048, p.2.testBit v.val = true ↔ (v ∈ S ∧ deg v = p.1) := by
      intro v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbs_mask p.1 p.2 hp v
    exact evalLeafBucket_eq_sum mode deg S p.1 p.2 hpm u qu ru
  rw [hmap_sum]
  have hmap : ∀ v ∈ S, deg v ∈ (bs.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨m, hm⟩ := hbs_cov v (Finset.mem_filter.mp hv).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(deg v, m), hm, rfl⟩)
  exact Finset.sum_fiberwise_of_maps_to (g := deg) hmap _

/-! ### Part 4: Soundness of `evalLeafMode` & `evalLeafL4Mode` -/

private lemma shr_and1_eq_ite_tb (n i : Nat) : ((n >>> i) &&& 1) = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  by_cases h : (n >>> i) % 2 = 1
  · simp [h]
  · have h0 : (n >>> i) % 2 = 0 := by omega
    simp [h0]

private lemma degQR5_bit_eq (mode : Nat) (v0 v1 v2 v3 v4 u : Fin 2048) (nb : Nat)
    (hu : nb.testBit u.val = true) :
    ((if modeHasM2 mode then
        (((nb &&& rm2N v0.val) >>> u.val) &&& 1) + (((nb &&& rm2N v1.val) >>> u.val) &&& 1) +
        (((nb &&& rm2N v2.val) >>> u.val) &&& 1) + (((nb &&& rm2N v3.val) >>> u.val) &&& 1) +
        (((nb &&& rm2N v4.val) >>> u.val) &&& 1)
      else 0),
     (((nb &&& rm3N v0.val) >>> u.val) &&& 1) + (((nb &&& rm3N v1.val) >>> u.val) &&& 1) +
     (((nb &&& rm3N v2.val) >>> u.val) &&& 1) + (((nb &&& rm3N v3.val) >>> u.val) &&& 1) +
     (((nb &&& rm3N v4.val) >>> u.val) &&& 1)) =
    degQR5 (modeT mode) v0 v1 v2 v3 v4 u := by
  have hq : ∀ w : Fin 2048,
      (if modeHasM2 mode then (((nb &&& rm2N w.val) >>> u.val) &&& 1) else 0) =
      (if modeT mode w u == 2 then 1 else 0) := by
    intro w
    have htb := testBit_modeM2_rm2 mode w u
    cases hm : modeHasM2 mode
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at htb ⊢
      have hne : (modeT mode w u == 2) = false := by
        cases hc : (modeT mode w u == 2)
        · rfl
        · have heq := beq_iff_eq.mp hc; simp [heq] at htb
      simp [hne]
    · simp only [hm, ↓reduceIte, shr_and1_eq_ite_tb, Nat.testBit_and, hu, Bool.true_and] at htb ⊢
      change (if (rm2 w).testBit u.val = true then 1 else 0) = _
      rw [htb]; cases hdec : decide (modeT mode w u = 2)
      · have hne : modeT mode w u ≠ 2 := of_decide_eq_false hdec
        simp [beq_false_of_ne hne]
      · have heq : modeT mode w u = 2 := of_decide_eq_true hdec
        simp [heq]
  have hr : ∀ w : Fin 2048,
      (((nb &&& rm3N w.val) >>> u.val) &&& 1) =
      (if modeT mode w u == 3 then 1 else 0) := by
    intro w
    rw [shr_and1_eq_ite_tb, Nat.testBit_and, hu, Bool.true_and]
    change (if (modeM3 mode w).testBit u.val = true then 1 else 0) = _
    rw [testBit_modeM3]
    cases hdec : decide (modeT mode w u = 3)
    · have hne : modeT mode w u ≠ 3 := of_decide_eq_false hdec
      simp [beq_false_of_ne hne]
    · have heq : modeT mode w u = 3 := of_decide_eq_true hdec
      simp [heq]
  unfold degQR5
  apply Prod.ext
  · dsimp only
    rw [← hq v0, ← hq v1, ← hq v2, ← hq v3, ← hq v4]
    cases modeHasM2 mode <;> simp
  · dsimp only
    rw [hr v0, hr v1, hr v2, hr v3, hr v4]

private lemma baseQR5_bit_eq (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) :
    ((if modeHasM2 mode then
        ((rm2N v0.val >>> v1.val) &&& 1) + ((rm2N v0.val >>> v2.val) &&& 1) + ((rm2N v0.val >>> v3.val) &&& 1) +
        ((rm2N v0.val >>> v4.val) &&& 1) + ((rm2N v1.val >>> v2.val) &&& 1) + ((rm2N v1.val >>> v3.val) &&& 1) +
        ((rm2N v1.val >>> v4.val) &&& 1) + ((rm2N v2.val >>> v3.val) &&& 1) + ((rm2N v2.val >>> v4.val) &&& 1) +
        ((rm2N v3.val >>> v4.val) &&& 1) else 0),
     ((rm3N v0.val >>> v1.val) &&& 1) + ((rm3N v0.val >>> v2.val) &&& 1) + ((rm3N v0.val >>> v3.val) &&& 1) +
     ((rm3N v0.val >>> v4.val) &&& 1) + ((rm3N v1.val >>> v2.val) &&& 1) + ((rm3N v1.val >>> v3.val) &&& 1) +
     ((rm3N v1.val >>> v4.val) &&& 1) + ((rm3N v2.val >>> v3.val) &&& 1) + ((rm3N v2.val >>> v4.val) &&& 1) +
     ((rm3N v3.val >>> v4.val) &&& 1)) =
    baseQR5 (modeT mode) v0 v1 v2 v3 v4 := by
  have hq : ∀ a b : Fin 2048,
      (if modeHasM2 mode then ((rm2N a.val >>> b.val) &&& 1) else 0) =
      (if modeT mode a b == 2 then 1 else 0) := by
    intro a b
    have htb := testBit_modeM2_rm2 mode a b
    cases hm : modeHasM2 mode
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit] at htb ⊢
      have hne : (modeT mode a b == 2) = false := by
        cases hc : (modeT mode a b == 2); rfl; simp [beq_iff_eq.mp hc] at htb
      simp [hne]
    · simp only [hm, ↓reduceIte, shr_and1_eq_ite_tb] at htb ⊢
      change (if (rm2 a).testBit b.val = true then 1 else 0) = _
      rw [htb]; cases hdec : decide (modeT mode a b = 2)
      · simp [beq_false_of_ne (of_decide_eq_false hdec)]
      · simp [of_decide_eq_true hdec]
  have hr : ∀ a b : Fin 2048,
      ((rm3N a.val >>> b.val) &&& 1) = (if modeT mode a b == 3 then 1 else 0) := by
    intro a b
    rw [shr_and1_eq_ite_tb]
    change (if (modeM3 mode a).testBit b.val = true then 1 else 0) = _
    rw [testBit_modeM3]
    cases hdec : decide (modeT mode a b = 3)
    · simp [beq_false_of_ne (of_decide_eq_false hdec)]
    · simp [of_decide_eq_true hdec]
  unfold baseQR5
  simp only [List.foldl_cons, List.foldl_nil, zero_add]
  apply Prod.ext
  · dsimp only
    rw [← hq v0 v1, ← hq v0 v2, ← hq v0 v3, ← hq v0 v4, ← hq v1 v2,
        ← hq v1 v3, ← hq v1 v4, ← hq v2 v3, ← hq v2 v4, ← hq v3 v4]
    cases modeHasM2 mode <;> simp
  · dsimp only
    rw [hr v0 v1, hr v0 v2, hr v0 v3, hr v0 v4, hr v1 v2,
        hr v1 v3, hr v1 v4, hr v2 v3, hr v2 v4, hr v3 v4]

private lemma testBit_one_shl (a k : Nat) : (1 <<< a).testBit k = decide (k = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = a
  · subst h; simp
  · by_cases hle : a ≤ k
    · have hne : k - a ≠ 0 := by omega
      have htb : (1 : Nat).testBit (k - a) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]; exact hne
      simp [hle, htb, h]
    · simp [hle, h]

/-- Coset coverage predicate for `useCoset = true` (`mode = 0`, `RedW`). -/
def CosetCovered (usedC : Nat) (vs : List (Fin 2048)) : Prop :=
  ∀ v ∈ vs, usedC.testBit (cidOf (base2048 v)).val = true

lemma cosetCovered_pair (v0 v1 : Fin 2048) :
    CosetCovered ((1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))) [v0, v1] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rw [Nat.testBit_or, testBit_one_shl, testBit_one_shl]
  rcases hv with rfl | rfl
  · simp [land1023_eq_base2048, cidOf]
  · simp [land1023_eq_base2048, cidOf]

lemma cosetCovered_cons (usedC : Nat) (r : Fin 2048) (vs : List (Fin 2048))
    (h : CosetCovered usedC vs) :
    CosetCovered (usedC ||| (1 <<< cidOfN (r.val &&& 1023))) (r :: vs) := by
  intro v hv
  rw [Nat.testBit_or, testBit_one_shl]
  rcases List.mem_cons.mp hv with rfl | hv'
  · simp [land1023_eq_base2048, cidOf]
  · rw [h v hv', Bool.true_or]

lemma flipCoset_fixes_of_not_usedC (usedC : Nat) (vs : List (Fin 2048))
    (hcov : CosetCovered usedC vs) (u : Fin 2048)
    (hfree : ((usedC >>> cidOfN (u.val &&& 1023)) &&& 1) == 0) :
    flipCoset (cidOf (base2048 u)) u = flipBit u ∧
    ∀ v ∈ vs, flipCoset (cidOf (base2048 u)) v = v := by
  refine ⟨by unfold flipCoset; simp, fun v hv => ?_⟩
  unfold flipCoset
  have hbit_u : usedC.testBit (cidOf (base2048 u)).val = false := by
    rw [shr_and1_eq_ite_tb] at hfree
    have heq : cidOfN (u.val &&& 1023) = (cidOf (base2048 u)).val := by
      simp [land1023_eq_base2048, cidOf]
    rw [heq] at hfree
    cases ht : usedC.testBit (cidOf (base2048 u)).val
    · rfl
    · simp [ht] at hfree
  have hbit_v : usedC.testBit (cidOf (base2048 v)).val = true := hcov v hv
  have hne : cidOf (base2048 v) ≠ cidOf (base2048 u) := by
    intro heq; rw [heq, hbit_u] at hbit_v; exact Bool.false_ne_true hbit_v
  simp [beq_false_of_ne hne]

lemma leafVertexSum_flipBit_of_redW (v0 v1 v2 v3 v4 : Fin 2048) (nbMask usedC3 : Nat)
    (hcov : CosetCovered usedC3 [v0, v1, v2, v3, v4])
    (hnb : ∀ g : Fin 2048 → Fin 2048, IsAutRedW g →
      g v0 = v0 → g v1 = v1 → g v2 = v2 → g v3 = v3 → g v4 = v4 →
      ∀ v : Fin 2048, nbMask.testBit (g v).val = nbMask.testBit v.val)
    (u : Fin 2048) (hfree : ((usedC3 >>> cidOfN (u.val &&& 1023)) &&& 1) == 0) :
    leafVertexSum 0 v0 v1 v2 v3 v4 nbMask (flipBit u) =
      leafVertexSum 0 v0 v1 v2 v3 v4 nbMask u := by
  set c := cidOf (base2048 u)
  obtain ⟨hu_eq, hfix⟩ := flipCoset_fixes_of_not_usedC usedC3 [v0, v1, v2, v3, v4] hcov u hfree
  have h0 : flipCoset c v0 = v0 := hfix v0 (by simp)
  have h1 : flipCoset c v1 = v1 := hfix v1 (by simp)
  have h2 : flipCoset c v2 = v2 := hfix v2 (by simp)
  have h3 : flipCoset c v3 = v3 := hfix v3 (by simp)
  have h4 : flipCoset c v4 = v4 := hfix v4 (by simp)
  rw [← hu_eq]
  exact leafVertexSum_invariant (isAutRedW_flipCoset c).toModeAut0 v0 v1 v2 v3 v4 nbMask
    (Or.inl ⟨h0, h1⟩) h2 h3 h4 (hnb (flipCoset c) (isAutRedW_flipCoset c) h0 h1 h2 h3 h4) u

/-- Helper: prove `nbMask = mA v0 &&& mA v1 &&& mA v2 &&& mA v3 &&& mA v4` is invariant under
    any `mode`-automorphism stabilizing `{v0, v1}` and fixing `v2, v3, v4`. -/
lemma nbMask5_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 v2 v3 v4 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0))
    (h2 : g v2 = v2) (h3 : g v3 = v3) (h4 : g v4 = v4) (v : Fin 2048) :
    (((((modeMA mode v0 &&& modeMA mode v1) &&& modeMA mode v2) &&& modeMA mode v3) &&& modeMA mode v4)).testBit (g v).val =
    (((((modeMA mode v0 &&& modeMA mode v1) &&& modeMA mode v2) &&& modeMA mode v3) &&& modeMA mode v4)).testBit v.val := by
  simp only [Nat.testBit_and]
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [modeMA_inv_eq hg h0, modeMA_inv_eq hg h1, modeMA_inv_eq hg h2,
        modeMA_inv_eq hg h3, modeMA_inv_eq hg h4]
  · rw [modeMA_inv_eq hg h1, modeMA_inv_eq hg h0, modeMA_inv_eq hg h2,
        modeMA_inv_eq hg h3, modeMA_inv_eq hg h4, Bool.and_comm ((modeMA mode v1).testBit v.val)]

/-- Bucket-list builder spec shared between `evalLeafMode.build` and `evalLeafL4Mode.buildB`. -/
private lemma buildBucketsN_spec (mode : Nat) (v0 v1 v2 v3 v4 : Fin 2048) (nb : Nat)
    (xs : List Nat) (hnd : xs.Nodup) (hsub : ∀ u ∈ xs, u < 2048 ∧ nb.testBit u = true)
    (vs0 : List (Nat × Nat × Nat)) (bs0 : List ((Nat × Nat) × Nat)) (S0 : Finset (Fin 2048))
    (hdisj : ∀ u ∈ xs, ∀ (hu : u < 2048), (⟨u, hu⟩ : Fin 2048) ∉ S0)
    (hvs0_nd : vs0.Nodup) (hbs0_nd : (bs0.map Prod.fst).Nodup)
    (hvs0_mem : ∀ u q r, (u, q, r) ∈ vs0 ↔
      ∃ hu : u < 2048, (⟨u, hu⟩ : Fin 2048) ∈ S0 ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 ⟨u, hu⟩ = (q, r))
    (hbs0_mask : ∀ k : Nat × Nat, ∀ v : Fin 2048,
      (((bs0.filter (fun p : (Nat × Nat) × Nat => p.1 == k)).map Prod.snd).foldl (· ||| ·) 0).testBit v.val = true ↔
      (v ∈ S0 ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k))
    (hbs0_cov : ∀ v ∈ S0, degQR5 (modeT mode) v0 v1 v2 v3 v4 v ∈ bs0.map Prod.fst) :
    let hasM2 := modeHasM2 mode
    let q0 := if hasM2 then nb &&& rm2N v0.val else 0
    let q1 := if hasM2 then nb &&& rm2N v1.val else 0
    let q2 := if hasM2 then nb &&& rm2N v2.val else 0
    let q3 := if hasM2 then nb &&& rm2N v3.val else 0
    let q4 := if hasM2 then nb &&& rm2N v4.val else 0
    let r0 := nb &&& rm3N v0.val
    let r1 := nb &&& rm3N v1.val
    let r2 := nb &&& rm3N v2.val
    let r3 := nb &&& rm3N v3.val
    let r4 := nb &&& rm3N v4.val
    let (vs, bs) := evalLeafMode.build mode q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 xs vs0 bs0
    vs.Nodup ∧ (bs.map Prod.fst).Nodup ∧
    (∀ u q r, (u, q, r) ∈ vs ↔
      ∃ hu : u < 2048, (u ∈ xs ∨ (⟨u, hu⟩ : Fin 2048) ∈ S0) ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 ⟨u, hu⟩ = (q, r)) ∧
    (∀ k : Nat × Nat, ∀ v : Fin 2048,
      (((bs.filter (fun p : (Nat × Nat) × Nat => p.1 == k)).map Prod.snd).foldl (· ||| ·) 0).testBit v.val = true ↔
      ((v.val ∈ xs ∨ v ∈ S0) ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k)) ∧
    (∀ v : Fin 2048, (v.val ∈ xs ∨ v ∈ S0) → degQR5 (modeT mode) v0 v1 v2 v3 v4 v ∈ bs.map Prod.fst) := by
  induction xs generalizing vs0 bs0 S0 with
  | nil =>
    dsimp only
    unfold evalLeafMode.build
    refine ⟨hvs0_nd, hbs0_nd, ?_, ?_, ?_⟩
    · intro u q r; simpa using hvs0_mem u q r
    · intro k v; simpa using hbs0_mask k v
    · intro v hv; rcases hv with h1 | h2; exact absurd h1 (by simp); exact hbs0_cov v h2
  | cons a tl ih =>
    dsimp only
    unfold evalLeafMode.build
    simp only [bindNat_eq]
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_notin, hnd_tl⟩ := hnd
    obtain ⟨ha_lt, ha_nb⟩ := hsub a (List.mem_cons_self ..)
    set aF : Fin 2048 := ⟨a, ha_lt⟩
    have hdeg_a := degQR5_bit_eq mode v0 v1 v2 v3 v4 aF nb ha_nb
    have hq_eq : (if mode ≥ 2 then
        (((if modeHasM2 mode = true then nb &&& rm2N v0.val else 0) >>> a) &&& 1) +
        (((if modeHasM2 mode = true then nb &&& rm2N v1.val else 0) >>> a) &&& 1) +
        (((if modeHasM2 mode = true then nb &&& rm2N v2.val else 0) >>> a) &&& 1) +
        (((if modeHasM2 mode = true then nb &&& rm2N v3.val else 0) >>> a) &&& 1) +
        (((if modeHasM2 mode = true then nb &&& rm2N v4.val else 0) >>> a) &&& 1)
      else 0) = (degQR5 (modeT mode) v0 v1 v2 v3 v4 aF).1 := by
      have hfst := congrArg Prod.fst hdeg_a
      change (if modeHasM2 mode = true then _ else 0) = _ at hfst
      cases hm : modeHasM2 mode
      · have hlt2 : ¬ mode ≥ 2 := of_decide_eq_false hm
        simp [hlt2, hm] at hfst ⊢; exact hfst
      · have hge2 : mode ≥ 2 := of_decide_eq_true hm
        simp only [hge2, ↓reduceIte, hm] at hfst ⊢; exact hfst
    have hr_eq : (((nb &&& rm3N v0.val) >>> a) &&& 1) + (((nb &&& rm3N v1.val) >>> a) &&& 1) +
        (((nb &&& rm3N v2.val) >>> a) &&& 1) + (((nb &&& rm3N v3.val) >>> a) &&& 1) +
        (((nb &&& rm3N v4.val) >>> a) &&& 1) = (degQR5 (modeT mode) v0 v1 v2 v3 v4 aF).2 :=
      congrArg Prod.snd hdeg_a
    rw [hq_eq, hr_eq]
    set qr := degQR5 (modeT mode) v0 v1 v2 v3 v4 aF
    obtain ⟨hbs_nd, hbs_mask⟩ := insertBucket_spec qr.1 qr.2 (1 <<< a) bs0 hbs0_nd
    have ha_notS0 : aF ∉ S0 := hdisj a (List.mem_cons_self ..) ha_lt
    have hvs1_nd : ((a, qr.1, qr.2) :: vs0).Nodup := by
      rw [List.nodup_cons]; refine ⟨fun hm => ?_, hvs0_nd⟩
      obtain ⟨_, hS, _⟩ := (hvs0_mem a qr.1 qr.2).mp hm
      exact ha_notS0 hS
    have hvs1_mem : ∀ u q r, (u, q, r) ∈ (a, qr.1, qr.2) :: vs0 ↔
        ∃ hu : u < 2048, (⟨u, hu⟩ : Fin 2048) ∈ insert aF S0 ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 ⟨u, hu⟩ = (q, r) := by
      intro u q r; rw [List.mem_cons, hvs0_mem]
      constructor
      · rintro (heq | ⟨hu, hS, hd⟩)
        · injection heq with hu hqr; injection hqr with hq hr; subst hu; subst hq; subst hr
          exact ⟨ha_lt, Finset.mem_insert_self aF S0, rfl⟩
        · exact ⟨hu, Finset.mem_insert_of_mem hS, hd⟩
      · rintro ⟨hu, hmem, hd⟩
        rw [Finset.mem_insert] at hmem
        rcases hmem with h1 | h2
        · have hua : u = a := congrArg Fin.val h1; subst hua
          left; have hqr : (qr.1, qr.2) = (q, r) := hd; injection hqr with hq hr; subst hq; subst hr; rfl
        · exact Or.inr ⟨hu, h2, hd⟩
    have hbs1_mask : ∀ k : Nat × Nat, ∀ v : Fin 2048,
        ((((insertBucket qr.1 qr.2 (1 <<< a) bs0).filter (fun p : (Nat × Nat) × Nat => p.1 == k)).map Prod.snd).foldl (· ||| ·) 0).testBit v.val = true ↔
        (v ∈ insert aF S0 ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k) := by
      intro k v
      rw [hbs_mask k, Nat.testBit_or, Bool.or_eq_true, hbs0_mask k v, Finset.mem_insert]
      by_cases hk : k = (qr.1, qr.2)
      · rw [if_pos hk, testBit_one_shl, decide_eq_true_eq]
        constructor
        · rintro (⟨hv, hd⟩ | hva)
          · exact ⟨Or.inr hv, hd⟩
          · have : v = aF := Fin.ext hva; subst this; exact ⟨Or.inl rfl, hk.symm⟩
        · rintro ⟨rfl | hv, hd⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨hv, hd⟩
      · rw [if_neg hk, Nat.zero_testBit]
        constructor
        · rintro (⟨hv, hd⟩ | hfalse)
          · exact ⟨Or.inr hv, hd⟩
          · exact absurd hfalse (by decide)
        · rintro ⟨rfl | hv, hd⟩
          · exact absurd hd.symm hk
          · exact Or.inl ⟨hv, hd⟩
    have hbs1_cov : ∀ v ∈ insert aF S0, degQR5 (modeT mode) v0 v1 v2 v3 v4 v ∈ (insertBucket qr.1 qr.2 (1 <<< a) bs0).map Prod.fst := by
      have hmem_k : ∀ (l : List ((Nat × Nat) × Nat)) (k : Nat × Nat),
          k = (qr.1, qr.2) ∨ k ∈ l.map Prod.fst →
          k ∈ (insertBucket qr.1 qr.2 (1 <<< a) l).map Prod.fst := by
        intro l k hk
        induction l with
        | nil => rcases hk with rfl | h; simp [insertBucket]; simp at h
        | cons y ys ihy =>
          unfold insertBucket; split_ifs with hy
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            rcases hk with rfl | (rfl | hys)
            · left; simp only [Bool.and_eq_true, beq_iff_eq] at hy; exact Prod.ext hy.1.symm hy.2.symm
            · exact Or.inl rfl
            · exact Or.inr hys
          · simp only [List.map_cons, List.mem_cons] at hk ⊢
            rcases hk with rfl | (rfl | hys)
            · exact Or.inr (ihy (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (ihy (Or.inr hys))
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hmem_k bs0 _ (Or.inl rfl)
      · exact hmem_k bs0 _ (Or.inr (hbs0_cov v hv'))
    have hdisj1 : ∀ u ∈ tl, ∀ hu : u < 2048, (⟨u, hu⟩ : Fin 2048) ∉ insert aF S0 := by
      intro u hu hult hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have hua : u = a := congrArg Fin.val h1; subst hua; exact ha_notin hu
      · exact hdisj u (List.mem_cons_of_mem a hu) hult h2
    have hres := ih hnd_tl (fun u hu => hsub u (List.mem_cons_of_mem a hu))
      ((a, qr.1, qr.2) :: vs0) (insertBucket qr.1 qr.2 (1 <<< a) bs0) (insert aF S0)
      hdisj1 hvs1_nd hbs_nd hvs1_mem hbs1_mask hbs1_cov
    refine ⟨hres.1, hres.2.1, ?_, ?_, ?_⟩
    · intro u q r; rw [hres.2.2.1]; constructor
      · rintro ⟨hu, h1 | h2, hd⟩
        · exact ⟨hu, Or.inl (List.mem_cons_of_mem a h1), hd⟩
        · rcases Finset.mem_insert.mp h2 with heq | hS
          · have hua : u = a := congrArg Fin.val heq
            subst hua; exact ⟨hu, Or.inl (List.mem_cons_self ..), hd⟩
          · exact ⟨hu, Or.inr hS, hd⟩
      · rintro ⟨hu, h1 | h2, hd⟩
        · rcases List.mem_cons.mp h1 with rfl | htl
          · exact ⟨hu, Or.inr (Finset.mem_insert_self aF S0), hd⟩
          · exact ⟨hu, Or.inl htl, hd⟩
        · exact ⟨hu, Or.inr (Finset.mem_insert_of_mem h2), hd⟩
    · intro k v; rw [hres.2.2.2.1]; constructor
      · rintro ⟨h1 | h2, hd⟩
        · exact ⟨Or.inl (List.mem_cons_of_mem a h1), hd⟩
        · rcases Finset.mem_insert.mp h2 with rfl | hS
          · exact ⟨Or.inl (List.mem_cons_self ..), hd⟩
          · exact ⟨Or.inr hS, hd⟩
      · rintro ⟨h1 | h2, hd⟩
        · rcases List.mem_cons.mp h1 with heq | htl
          · exact ⟨Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext heq))), hd⟩
          · exact ⟨Or.inl htl, hd⟩
        · exact ⟨Or.inr (Finset.mem_insert_of_mem h2), hd⟩
    · intro v hv; apply hres.2.2.2.2
      rcases hv with h1 | h2
      · rcases List.mem_cons.mp h1 with heq | htl
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
        · exact Or.inl htl
      · exact Or.inr (Finset.mem_insert_of_mem h2)

/-- `evalLeafL4Mode.buildB` produces the exact same buckets as `(evalLeafMode.build ...).2`. -/
private lemma buildB_eq_build_snd (mode : Nat) (q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 : Nat)
    (xs : List Nat) (vs0 : List (Nat × Nat × Nat)) (bs0 : List ((Nat × Nat) × Nat)) :
    evalLeafL4Mode.buildB mode q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 xs bs0 =
    (evalLeafMode.build mode q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 xs vs0 bs0).2 := by
  induction xs generalizing vs0 bs0 with
  | nil => rfl
  | cons u rest ih =>
    unfold evalLeafL4Mode.buildB evalLeafMode.build
    simp only [bindNat_eq]
    exact ih _ _

/-- Exact soundness of `evalLeafMode` (both `useCoset = false` and `useCoset = true` for `mode = 0`). -/
theorem evalLeafMode_eq (mode : Nat) (useCoset : Bool) (usedC3 : Nat)
    (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat)
    (hcoset : useCoset = true → mode = 0 ∧ CosetCovered usedC3 [v0, v1, v2, v3, v4] ∧
      ∀ g : Fin 2048 → Fin 2048, IsAutRedW g →
        g v0 = v0 → g v1 = v1 → g v2 = v2 → g v3 = v3 → g v4 = v4 →
        ∀ v : Fin 2048, nbMask.testBit (g v).val = nbMask.testBit v.val) :
    evalLeafMode mode useCoset usedC3 v0.val v1.val v2.val v3.val v4.val nbMask =
      leafTarget mode v0 v1 v2 v3 v4 nbMask := by
  rw [leafTarget_eq_sum_vertex]
  unfold evalLeafMode
  simp only [bindNat_eq]
  have hge_iff : ∀ {α : Type} (x y : α), (if mode ≥ 2 then x else y) = (if modeHasM2 mode then x else y) := fun x y => by
    unfold modeHasM2; by_cases h : mode ≥ 2 <;> simp [h]
  have hnest : ∀ (a : Nat), (if modeHasM2 mode then nbMask &&& (if modeHasM2 mode then a else 0) else 0) =
      (if modeHasM2 mode then nbMask &&& a else 0) := fun a => by
    cases modeHasM2 mode <;> simp
  have hqb_nest : (if modeHasM2 mode then
        (((if modeHasM2 mode then rm2N v0.val else 0) >>> v1.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v0.val else 0) >>> v2.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v0.val else 0) >>> v3.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v0.val else 0) >>> v4.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v1.val else 0) >>> v2.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v1.val else 0) >>> v3.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v1.val else 0) >>> v4.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v2.val else 0) >>> v3.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v2.val else 0) >>> v4.val) &&& 1) +
        (((if modeHasM2 mode then rm2N v3.val else 0) >>> v4.val) &&& 1) else 0) =
      (if modeHasM2 mode then
        ((rm2N v0.val >>> v1.val) &&& 1) + ((rm2N v0.val >>> v2.val) &&& 1) + ((rm2N v0.val >>> v3.val) &&& 1) +
        ((rm2N v0.val >>> v4.val) &&& 1) + ((rm2N v1.val >>> v2.val) &&& 1) + ((rm2N v1.val >>> v3.val) &&& 1) +
        ((rm2N v1.val >>> v4.val) &&& 1) + ((rm2N v2.val >>> v3.val) &&& 1) + ((rm2N v2.val >>> v4.val) &&& 1) +
        ((rm2N v3.val >>> v4.val) &&& 1) else 0) := by
    cases modeHasM2 mode <;> simp
  simp only [hge_iff, hnest, hqb_nest]
  have hspec := buildBucketsN_spec mode v0 v1 v2 v3 v4 nbMask
    (extractMask2048N nbMask) (extractMask2048N_nodup nbMask)
    (fun u hu => (mem_extractMask2048N nbMask u).mp hu)
    [] [] ∅ (by simp) List.nodup_nil List.nodup_nil (by simp) (by simp) (by simp)
  dsimp only at hspec
  set buildRes := evalLeafMode.build mode
      (if modeHasM2 mode then nbMask &&& rm2N v0.val else 0)
      (if modeHasM2 mode then nbMask &&& rm2N v1.val else 0)
      (if modeHasM2 mode then nbMask &&& rm2N v2.val else 0)
      (if modeHasM2 mode then nbMask &&& rm2N v3.val else 0)
      (if modeHasM2 mode then nbMask &&& rm2N v4.val else 0)
      (nbMask &&& rm3N v0.val) (nbMask &&& rm3N v1.val) (nbMask &&& rm3N v2.val)
      (nbMask &&& rm3N v3.val) (nbMask &&& rm3N v4.val)
      (extractMask2048N nbMask) [] []
  obtain ⟨hvs_nd, hbs_nd, hvs_mem, hbs_mask0, hbs_cov0⟩ := hspec
  set vs := buildRes.1; set bs := buildRes.2
  have hbs_mask : ∀ (k : Nat × Nat) (m : Nat), (k, m) ∈ bs →
      ∀ v : Fin 2048, m.testBit v.val = true ↔ (nbMask.testBit v.val = true ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k) := by
    intro k m hm v
    have hf := filter_unique_of_nodup bs hbs_nd k m hm
    have h0 := hbs_mask0 k v
    rw [hf] at h0
    simpa [mem_extractMask2048N] using h0
  have hbs_cov : ∀ v : Fin 2048, nbMask.testBit v.val = true →
      ∃ m, (degQR5 (modeT mode) v0 v1 v2 v3 v4 v, m) ∈ bs := by
    intro v hv
    have hmem := hbs_cov0 v (Or.inl ((mem_extractMask2048N nbMask v.val).mpr ⟨v.isLt, hv⟩))
    obtain ⟨⟨k, m⟩, hkm, rfl⟩ := List.mem_map.mp hmem
    exact ⟨m, hkm⟩
  have hbase := baseQR5_bit_eq mode v0 v1 v2 v3 v4
  have hqb : (if modeHasM2 mode then
        ((rm2N v0.val >>> v1.val) &&& 1) + ((rm2N v0.val >>> v2.val) &&& 1) + ((rm2N v0.val >>> v3.val) &&& 1) +
        ((rm2N v0.val >>> v4.val) &&& 1) + ((rm2N v1.val >>> v2.val) &&& 1) + ((rm2N v1.val >>> v3.val) &&& 1) +
        ((rm2N v1.val >>> v4.val) &&& 1) + ((rm2N v2.val >>> v3.val) &&& 1) + ((rm2N v2.val >>> v4.val) &&& 1) +
        ((rm2N v3.val >>> v4.val) &&& 1) else 0) = (baseQR5 (modeT mode) v0 v1 v2 v3 v4).1 :=
    congrArg Prod.fst hbase
  have hrb : (((rm3N v0.val >>> v1.val) &&& 1) + ((rm3N v0.val >>> v2.val) &&& 1) + ((rm3N v0.val >>> v3.val) &&& 1) +
         ((rm3N v0.val >>> v4.val) &&& 1) + ((rm3N v1.val >>> v2.val) &&& 1) + ((rm3N v1.val >>> v3.val) &&& 1) +
         ((rm3N v1.val >>> v4.val) &&& 1) + ((rm3N v2.val >>> v3.val) &&& 1) + ((rm3N v2.val >>> v4.val) &&& 1) +
         ((rm3N v3.val >>> v4.val) &&& 1)) = (baseQR5 (modeT mode) v0 v1 v2 v3 v4).2 :=
    congrArg Prod.snd hbase
  rw [hqb, hrb, shl_56_eq_mul_monomNat]
  apply congrArg (· * _)
  set S := Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true)
  let gterm : (Nat × Nat × Nat) → Nat := fun p =>
    if useCoset then
      if ((usedC3 >>> cidOfN (p.1 &&& 1023)) &&& 1) == 0 && ((nbMask >>> (p.1 ^^^ 1024)) &&& 1) == 1 then
        if p.1 < 1024 then 2 * evalLeafVertexMode mode bs p.1 p.2.1 p.2.2 else 0
      else evalLeafVertexMode mode bs p.1 p.2.1 p.2.2
    else evalLeafVertexMode mode bs p.1 p.2.1 p.2.2
  have hfold : vs.foldl (fun acc (u, qu, ru) =>
      if useCoset then
        if ((usedC3 >>> cidOfN (u &&& 1023)) &&& 1) == 0 && ((nbMask >>> (u ^^^ 1024)) &&& 1) == 1 then
          if u < 1024 then acc + 2 * evalLeafVertexMode mode bs u qu ru else acc
        else acc + evalLeafVertexMode mode bs u qu ru
      else acc + evalLeafVertexMode mode bs u qu ru) 0 = (vs.map gterm).sum := by
    have h := foldl_add_step
      (fun acc (p : Nat × Nat × Nat) =>
        if useCoset then
          if ((usedC3 >>> cidOfN (p.1 &&& 1023)) &&& 1) == 0 && ((nbMask >>> (p.1 ^^^ 1024)) &&& 1) == 1 then
            if p.1 < 1024 then acc + 2 * evalLeafVertexMode mode bs p.1 p.2.1 p.2.2 else acc
          else acc + evalLeafVertexMode mode bs p.1 p.2.1 p.2.2
        else acc + evalLeafVertexMode mode bs p.1 p.2.1 p.2.2)
      gterm
      (fun acc p => by
        dsimp only [gterm]
        split_ifs <;> simp)
      vs 0
    simpa using h
  rw [hfold, ← List.sum_toFinset _ hvs_nd]
  -- Reindex `vs.toFinset` to `S : Finset (Fin 2048)`!
  have hbij : (∑ p ∈ vs.toFinset, gterm p) =
      ∑ u ∈ S,
        if useCoset then
          if ((usedC3 >>> cidOfN (u.val &&& 1023)) &&& 1) == 0 && nbMask.testBit (flipBit u).val then
            if u.val < 1024 then 2 * leafVertexSum mode v0 v1 v2 v3 v4 nbMask u else 0
          else leafVertexSum mode v0 v1 v2 v3 v4 nbMask u
        else leafVertexSum mode v0 v1 v2 v3 v4 nbMask u := by
    apply Finset.sum_nbij (fun p => if h : p.1 < 2048 then (⟨p.1, h⟩ : Fin 2048) else 0)
    · intro ⟨u, qu, ru⟩ hp
      obtain ⟨hu, hmem, _⟩ := (hvs_mem u qu ru).mp (List.mem_toFinset.mp hp)
      rw [dif_pos hu]
      rcases hmem with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_extractMask2048N nbMask u).mp h1).2⟩
      · exact absurd h2 (Finset.notMem_empty _)
    · intro ⟨u1, q1, r1⟩ h1 ⟨u2, q2, r2⟩ h2 heq
      obtain ⟨hu1, _, hd1⟩ := (hvs_mem u1 q1 r1).mp (List.mem_toFinset.mp h1)
      obtain ⟨hu2, _, hd2⟩ := (hvs_mem u2 q2 r2).mp (List.mem_toFinset.mp h2)
      dsimp only at heq
      rw [dif_pos hu1, dif_pos hu2] at heq
      have hu : u1 = u2 := congrArg Fin.val heq
      subst hu
      have hqr := hd1.symm.trans hd2
      injection hqr with hq hr; subst hq; subst hr; rfl
    · intro u hu
      have hunb := (Finset.mem_filter.mp hu).2
      set qr := degQR5 (modeT mode) v0 v1 v2 v3 v4 u
      have hmem : (u.val, qr.1, qr.2) ∈ vs := (hvs_mem u.val qr.1 qr.2).mpr
        ⟨u.isLt, Or.inl ((mem_extractMask2048N nbMask u.val).mpr ⟨u.isLt, hunb⟩), rfl⟩
      exact ⟨(u.val, qr.1, qr.2), List.mem_toFinset.mpr hmem, by dsimp only; rw [dif_pos u.isLt]⟩
    · intro ⟨u, qu, ru⟩ hp
      obtain ⟨hu, _, hd⟩ := (hvs_mem u qu ru).mp (List.mem_toFinset.mp hp)
      rw [dif_pos hu]
      set uF : Fin 2048 := ⟨u, hu⟩
      have hq : qu = (degQR5 (modeT mode) v0 v1 v2 v3 v4 uF).1 := (congrArg Prod.fst hd).symm
      have hr : ru = (degQR5 (modeT mode) v0 v1 v2 v3 v4 uF).2 := (congrArg Prod.snd hd).symm
      have hval : evalLeafVertexMode mode bs u qu ru = leafVertexSum mode v0 v1 v2 v3 v4 nbMask uF := by
        rw [hq, hr]; exact evalLeafVertexMode_eq_sum mode v0 v1 v2 v3 v4 nbMask bs hbs_nd hbs_mask hbs_cov uF
      have htb : (((nbMask >>> (u ^^^ 1024)) &&& 1) == 1) = nbMask.testBit (flipBit uF).val := by
        rw [← flipBit_val_eq_xor1024 uF, shr_and1_eq_ite_tb]
        cases nbMask.testBit (flipBit uF).val <;> rfl
      dsimp only [gterm]
      rw [hval, htb]
  rw [hbij]
  cases hc : useCoset
  · simp
  · simp only [↓reduceIte]
    obtain ⟨hmode0, hcov, hnb_inv⟩ := hcoset hc
    subst hmode0
    let paired : Fin 2048 → Bool := fun u =>
      ((usedC3 >>> cidOfN (u.val &&& 1023)) &&& 1) == 0 && nbMask.testBit (flipBit u).val
    let f : Fin 2048 → Nat := leafVertexSum 0 v0 v1 v2 v3 v4 nbMask
    change (∑ u ∈ S, if paired u then (if u.val < 1024 then 2 * f u else 0) else f u) = ∑ u ∈ S, f u
    rw [← Finset.sum_filter_add_sum_filter_not S (fun u => paired u = true),
        ← Finset.sum_filter_add_sum_filter_not S (fun u => paired u = true) f]
    apply congrArg₂ (· + ·)
    · rw [Finset.sum_congr rfl (fun u hu => if_pos (Finset.mem_filter.mp hu).2)]
      set P := S.filter (fun u => paired u = true)
      rw [← Finset.sum_filter_add_sum_filter_not P (fun u => u.val < 1024),
          ← Finset.sum_filter_add_sum_filter_not P (fun u => u.val < 1024) f]
      have hhi0 : ∑ u ∈ P.filter (fun u => ¬ u.val < 1024), (if u.val < 1024 then 2 * f u else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => if_neg (Finset.mem_filter.mp hu).2
      rw [hhi0, add_zero]
      have hlo : ∑ u ∈ P.filter (fun u => u.val < 1024), (if u.val < 1024 then 2 * f u else 0) =
          ∑ u ∈ P.filter (fun u => u.val < 1024), f u + ∑ u ∈ P.filter (fun u => u.val < 1024), f u := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u hu
        rw [if_pos (Finset.mem_filter.mp hu).2, two_mul]
      rw [hlo]
      apply congrArg ((∑ u ∈ P.filter (fun u => u.val < 1024), f u) + ·)
      -- Bijection `flipBit` between `P.filter (< 1024)` and `P.filter (¬ < 1024)`!
      apply Finset.sum_nbij flipBit
      · intro u hu
        simp only [Finset.mem_filter, P, S, paired, Bool.and_eq_true] at hu ⊢
        obtain ⟨⟨⟨_, hunb⟩, hfree, hflipnb⟩, hlt⟩ := hu
        have hbase : (flipBit u).val &&& 1023 = u.val &&& 1023 := by
          rw [land1023_eq_base2048, land1023_eq_base2048]; unfold flipBit; rw [base2048_mk2048]
        have hge : ¬ (flipBit u).val < 1024 := by
          unfold flipBit mk2048 layer2048; simp only [show ¬ 1024 ≤ u.val by omega, decide_false, Bool.not_false, ↓reduceIte]; omega
        refine ⟨⟨⟨Finset.mem_univ _, hflipnb⟩, by rw [hbase]; exact hfree, by rw [flipBit_invol]; exact hunb⟩, hge⟩
      · intro a _ b _ hab; exact (Function.Involutive.bijective flipBit_invol).1 hab
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, P, S, paired, Bool.and_eq_true] at hy
        obtain ⟨⟨⟨_, hynb⟩, hfree, hflipnb⟩, hge⟩ := hy
        have hbase : (flipBit y).val &&& 1023 = y.val &&& 1023 := by
          rw [land1023_eq_base2048, land1023_eq_base2048]; unfold flipBit; rw [base2048_mk2048]
        have hlt : (flipBit y).val < 1024 := by
          unfold flipBit mk2048 layer2048; simp only [show 1024 ≤ y.val by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact (base2048 y).isLt
        refine ⟨flipBit y, ?_, flipBit_invol y⟩
        simp only [Finset.mem_coe, Finset.mem_filter, P, S, paired, Bool.and_eq_true]
        exact ⟨⟨⟨Finset.mem_univ _, hflipnb⟩, by rw [hbase]; exact hfree, by rw [flipBit_invol]; exact hynb⟩, hlt⟩
      · intro u hu
        simp only [Finset.mem_filter, P, paired, Bool.and_eq_true] at hu
        exact (leafVertexSum_flipBit_of_redW v0 v1 v2 v3 v4 nbMask usedC3 hcov hnb_inv u hu.1.2.1).symm
    · exact Finset.sum_congr rfl (fun u hu => if_neg (Finset.mem_filter.mp hu).2)

/-- Extract `o.1 < 2048 ∧ nbMask.testBit o.1 = true` from `checkOrbitTreesN = true`. -/
lemma checkOrbitTreesN_mem_nbMask (prim : Nat → Nat → Nat) (words : List (List Nat))
    (canFlip : Nat → Bool) (nbMask : Nat) (orbits : List (Nat × Nat × List (Nat × Option Nat)))
    (hcheck : checkOrbitTreesN prim words canFlip nbMask orbits = true) :
    ∀ o ∈ orbits, o.1 < 2048 ∧ nbMask.testBit o.1 = true := by
  have hgo : ∀ (os : List (Nat × Nat × List (Nat × Option Nat))) (ar : Nat),
      checkOrbitTreesN.go prim words canFlip nbMask os ar = true →
      ∀ o ∈ os, o.1 < 2048 ∧ nbMask.testBit o.1 = true := by
    intro os
    induction os with
    | nil => intro _ _ _ ho; simp at ho
    | cons o rest ih =>
      rcases o with ⟨r, m, edges⟩
      intro ar h
      unfold checkOrbitTreesN.go at h
      simp only [bindNat_eq] at h
      cases hwalk : walkOrbitN prim words canFlip nbMask r edges with
      | none => simp [hwalk] at h
      | some rc =>
        rcases rc with ⟨reached, cnt⟩
        simp only [hwalk] at h
        by_cases hbad : (cnt != m || (ar &&& reached) != 0) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          unfold walkOrbitN at hwalk
          by_cases hr_ok : (r < 2048 && ((nbMask >>> r) &&& 1) == 1) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq, shr_and1_eq_ite_tb] at hr_ok
            have htb : nbMask.testBit r = true := by
              cases ht : nbMask.testBit r; simp [ht] at hr_ok; rfl
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hr_ok.1, htb⟩
            · exact ih (ar ||| reached) h x hx'
          · rw [if_pos (by cases hb : (r < 2048 && ((nbMask >>> r) &&& 1) == 1); rfl; exact absurd hb hr_ok)] at hwalk
            cases hwalk
  exact hgo orbits 0 hcheck

/-- Soundness of `checkStabN`. -/
lemma checkStabN_spec (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (v0 v1 : Fin 2048) (fixed : List (Fin 2048)) (words : List (List Nat))
    (hcheck : checkStabN prim v0.val v1.val (fixed.map Fin.val) words = true) :
    ∀ w ∈ words,
      ((applyWordFin primFin w v0 = v0 ∧ applyWordFin primFin w v1 = v1) ∨
       (applyWordFin primFin w v0 = v1 ∧ applyWordFin primFin w v1 = v0)) ∧
      ∀ v ∈ fixed, applyWordFin primFin w v = v := by
  unfold checkStabN at hcheck
  rw [List.all_eq_true] at hcheck
  intro w hw
  have h := hcheck w hw
  simp only [bindNat_eq, applyWordN_eq prim primFin hprim, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.all_eq_true, List.mem_map] at h
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  · intro v hv
    have hfv := h.2 v.val ⟨v, hv, rfl⟩
    rw [applyWordN_eq prim primFin hprim] at hfv
    exact Fin.ext hfv

/-- Exact soundness of Level-4 orbit-reduced `evalLeafL4Mode`! -/
theorem evalLeafL4Mode_eq (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool) (usedC3 : Nat)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (v0 v1 v2 v3 v4 : Fin 2048) (nbMask : Nat)
    (hnb_aut : ∀ g : Fin 2048 → Fin 2048, IsModeAut mode g →
      ((g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0)) →
      g v2 = v2 → g v3 = v3 → g v4 = v4 →
      ∀ v : Fin 2048, nbMask.testBit (g v).val = nbMask.testBit v.val)
    (hcoset : useCoset = true → mode = 0 ∧ CosetCovered usedC3 [v0, v1, v2, v3, v4])
    (words3 : List (List Nat)) (orbits4 : List (Nat × Nat × List (Nat × Option Nat)))
    (val : Nat)
    (heval : evalLeafL4Mode prim mode useCoset usedC3 v0.val v1.val v2.val v3.val v4.val nbMask words3 orbits4 = some val) :
    val = leafTarget mode v0 v1 v2 v3 v4 nbMask := by
  unfold evalLeafL4Mode at heval
  by_cases hemp : orbits4.isEmpty = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at heval
    rw [← heval]
    exact evalLeafMode_eq mode useCoset usedC3 v0 v1 v2 v3 v4 nbMask (fun hc => by
      obtain ⟨hm0, hcov⟩ := hcoset hc
      refine ⟨hm0, hcov, fun g hg h0 h1 h2 h3 h4 v => ?_⟩
      subst hm0; exact hnb_aut g hg.toModeAut0 (Or.inl ⟨h0, h1⟩) h2 h3 h4 v)
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hstab : checkStabN prim v0.val v1.val [v2.val, v3.val, v4.val] words3 = true
    · simp only [hstab, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bindNat_eq] at heval
      set canFlip : Nat → Bool :=
        if useCoset then fun u => ((usedC3 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
      by_cases horb : checkOrbitTreesN prim words3 canFlip nbMask orbits4 = true
      · simp only [horb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
        rw [← heval, leafTarget_eq_sum_vertex]
        have hbase := baseQR5_bit_eq mode v0 v1 v2 v3 v4
        have hqb : (if modeHasM2 mode then
            ((rm2N v0.val >>> v1.val) &&& 1) + ((rm2N v0.val >>> v2.val) &&& 1) + ((rm2N v0.val >>> v3.val) &&& 1) +
            ((rm2N v0.val >>> v4.val) &&& 1) + ((rm2N v1.val >>> v2.val) &&& 1) + ((rm2N v1.val >>> v3.val) &&& 1) +
            ((rm2N v1.val >>> v4.val) &&& 1) + ((rm2N v2.val >>> v3.val) &&& 1) + ((rm2N v2.val >>> v4.val) &&& 1) +
            ((rm2N v3.val >>> v4.val) &&& 1) else 0) = (baseQR5 (modeT mode) v0 v1 v2 v3 v4).1 :=
          congrArg Prod.fst hbase
        have hrb : (((rm3N v0.val >>> v1.val) &&& 1) + ((rm3N v0.val >>> v2.val) &&& 1) + ((rm3N v0.val >>> v3.val) &&& 1) +
            ((rm3N v0.val >>> v4.val) &&& 1) + ((rm3N v1.val >>> v2.val) &&& 1) + ((rm3N v1.val >>> v3.val) &&& 1) +
            ((rm3N v1.val >>> v4.val) &&& 1) + ((rm3N v2.val >>> v3.val) &&& 1) + ((rm3N v2.val >>> v4.val) &&& 1) +
            ((rm3N v3.val >>> v4.val) &&& 1)) = (baseQR5 (modeT mode) v0 v1 v2 v3 v4).2 :=
          congrArg Prod.snd hbase
        have hge_iff : ∀ {α : Type} (x y : α), (if mode ≥ 2 then x else y) = (if modeHasM2 mode then x else y) := fun x y => by
          unfold modeHasM2; by_cases h : mode ≥ 2 <;> simp [h]
        have hnest : ∀ (a : Nat), (if modeHasM2 mode then nbMask &&& (if modeHasM2 mode then a else 0) else 0) =
            (if modeHasM2 mode then nbMask &&& a else 0) := fun a => by
          cases modeHasM2 mode <;> simp
        have hqb_nest : (if modeHasM2 mode then
              (((if modeHasM2 mode then rm2N v0.val else 0) >>> v1.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v0.val else 0) >>> v2.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v0.val else 0) >>> v3.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v0.val else 0) >>> v4.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v1.val else 0) >>> v2.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v1.val else 0) >>> v3.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v1.val else 0) >>> v4.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v2.val else 0) >>> v3.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v2.val else 0) >>> v4.val) &&& 1) +
              (((if modeHasM2 mode then rm2N v3.val else 0) >>> v4.val) &&& 1) else 0) =
            (if modeHasM2 mode then
              ((rm2N v0.val >>> v1.val) &&& 1) + ((rm2N v0.val >>> v2.val) &&& 1) + ((rm2N v0.val >>> v3.val) &&& 1) +
              ((rm2N v0.val >>> v4.val) &&& 1) + ((rm2N v1.val >>> v2.val) &&& 1) + ((rm2N v1.val >>> v3.val) &&& 1) +
              ((rm2N v1.val >>> v4.val) &&& 1) + ((rm2N v2.val >>> v3.val) &&& 1) + ((rm2N v2.val >>> v4.val) &&& 1) +
              ((rm2N v3.val >>> v4.val) &&& 1) else 0) := by
          cases modeHasM2 mode <;> simp
        simp only [hge_iff, hnest, hqb_nest, hqb, hrb]
        rw [shl_56_eq_mul_monomNat]
        apply congrArg (· * _)
        -- Bucket spec via `buildB_eq_build_snd` + `buildBucketsN_spec`
        rw [buildB_eq_build_snd _ _ _ _ _ _ _ _ _ _ _ _ [] []]
        have hspec := buildBucketsN_spec mode v0 v1 v2 v3 v4 nbMask
          (extractMask2048N nbMask) (extractMask2048N_nodup nbMask)
          (fun u hu => (mem_extractMask2048N nbMask u).mp hu)
          [] [] ∅ (by simp) List.nodup_nil List.nodup_nil (by simp) (by simp) (by simp)
        dsimp only at hspec
        set bs := (evalLeafMode.build mode
          (if modeHasM2 mode then nbMask &&& rm2N v0.val else 0)
          (if modeHasM2 mode then nbMask &&& rm2N v1.val else 0)
          (if modeHasM2 mode then nbMask &&& rm2N v2.val else 0)
          (if modeHasM2 mode then nbMask &&& rm2N v3.val else 0)
          (if modeHasM2 mode then nbMask &&& rm2N v4.val else 0)
          (nbMask &&& rm3N v0.val) (nbMask &&& rm3N v1.val) (nbMask &&& rm3N v2.val)
          (nbMask &&& rm3N v3.val) (nbMask &&& rm3N v4.val)
          (extractMask2048N nbMask) [] []).2
        obtain ⟨_, hbs_nd, _, hbs_mask0, hbs_cov0⟩ := hspec
        have hbs_mask : ∀ (k : Nat × Nat) (m : Nat), (k, m) ∈ bs →
            ∀ v : Fin 2048, m.testBit v.val = true ↔ (nbMask.testBit v.val = true ∧ degQR5 (modeT mode) v0 v1 v2 v3 v4 v = k) := by
          intro k m hm v
          have hf := filter_unique_of_nodup bs hbs_nd k m hm
          have h0 := hbs_mask0 k v; rw [hf] at h0; simpa [mem_extractMask2048N] using h0
        have hbs_cov : ∀ v : Fin 2048, nbMask.testBit v.val = true →
            ∃ m, (degQR5 (modeT mode) v0 v1 v2 v3 v4 v, m) ∈ bs := by
          intro v hv
          have hmem := hbs_cov0 v (Or.inl ((mem_extractMask2048N nbMask v.val).mpr ⟨v.isLt, hv⟩))
          obtain ⟨⟨k, m⟩, hkm, rfl⟩ := List.mem_map.mp hmem
          exact ⟨m, hkm⟩
        -- Orbit-tree invariance of `leafVertexSum`!
        have hstab_spec := checkStabN_spec prim primFin hprim v0 v1 [v2, v3, v4] words3 hstab
        have hwords_inv : ∀ w ∈ words3, ∀ u : Fin 2048,
            leafVertexSum mode v0 v1 v2 v3 v4 nbMask (applyWordFin primFin w u) =
            leafVertexSum mode v0 v1 v2 v3 v4 nbMask u := by
          intro w hw u
          obtain ⟨h01, hfix⟩ := hstab_spec w hw
          have hg := IsModeAut.applyWordFin primFin haut w
          have h2 : applyWordFin primFin w v2 = v2 := hfix v2 (by simp)
          have h3 : applyWordFin primFin w v3 = v3 := hfix v3 (by simp)
          have h4 : applyWordFin primFin w v4 = v4 := hfix v4 (by simp)
          exact leafVertexSum_invariant hg v0 v1 v2 v3 v4 nbMask h01 h2 h3 h4
            (hnb_aut _ hg h01 h2 h3 h4) u
        have hflip_inv : ∀ u : Fin 2048, canFlip u.val = true →
            leafVertexSum mode v0 v1 v2 v3 v4 nbMask (flipBit u) =
            leafVertexSum mode v0 v1 v2 v3 v4 nbMask u := by
          intro u hcf
          cases hc : useCoset
          · simp [canFlip, hc] at hcf
          · simp only [canFlip, hc, ↓reduceIte] at hcf
            obtain ⟨hm0, hcov⟩ := hcoset hc
            subst hm0
            exact leafVertexSum_flipBit_of_redW v0 v1 v2 v3 v4 nbMask usedC3 hcov
              (fun g hg h0 h1 h2 h3 h4 v => hnb_aut g hg.toModeAut0 (Or.inl ⟨h0, h1⟩) h2 h3 h4 v) u hcf
        have horb_sum := (sum_mask2048_eq_of_checkOrbitTreesN prim primFin hprim words3 canFlip nbMask orbits4
          (leafVertexSum mode v0 v1 v2 v3 v4 nbMask) hwords_inv hflip_inv horb).2
        rw [horb_sum]
        have hmem_nb := checkOrbitTreesN_mem_nbMask prim words3 canFlip nbMask orbits4 horb
        have hfold := foldl_add_step
          (fun acc (o : Nat × Nat × List (Nat × Option Nat)) =>
            let u4 := o.1; let m4 := o.2.1
            let qu := if modeHasM2 mode then
              (((if modeHasM2 mode then nbMask &&& rm2N v0.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v1.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v2.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v3.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v4.val else 0) >>> u4) &&& 1)
              else 0
            let ru :=
              (((nbMask &&& rm3N v0.val) >>> u4) &&& 1) + (((nbMask &&& rm3N v1.val) >>> u4) &&& 1) +
              (((nbMask &&& rm3N v2.val) >>> u4) &&& 1) + (((nbMask &&& rm3N v3.val) >>> u4) &&& 1) +
              (((nbMask &&& rm3N v4.val) >>> u4) &&& 1)
            acc + m4 * evalLeafVertexMode mode bs u4 qu ru)
          (fun o =>
            let u4 := o.1; let m4 := o.2.1
            let qu := if modeHasM2 mode then
              (((if modeHasM2 mode then nbMask &&& rm2N v0.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v1.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v2.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v3.val else 0) >>> u4) &&& 1) +
              (((if modeHasM2 mode then nbMask &&& rm2N v4.val else 0) >>> u4) &&& 1)
              else 0
            let ru :=
              (((nbMask &&& rm3N v0.val) >>> u4) &&& 1) + (((nbMask &&& rm3N v1.val) >>> u4) &&& 1) +
              (((nbMask &&& rm3N v2.val) >>> u4) &&& 1) + (((nbMask &&& rm3N v3.val) >>> u4) &&& 1) +
              (((nbMask &&& rm3N v4.val) >>> u4) &&& 1)
            m4 * evalLeafVertexMode mode bs u4 qu ru)
          (fun _ _ => rfl) orbits4 0
        rw [hfold, zero_add]
        apply congrArg List.sum
        apply List.map_congr_left
        intro o ho
        obtain ⟨hu4_lt, hu4_nb⟩ := hmem_nb o ho
        rw [dif_pos hu4_lt, smul_eq_mul]
        apply congrArg (o.2.1 * ·)
        set u4F : Fin 2048 := ⟨o.1, hu4_lt⟩
        have hdeg := degQR5_bit_eq mode v0 v1 v2 v3 v4 u4F nbMask hu4_nb
        have hq_eq : (if modeHasM2 mode then
            (((if modeHasM2 mode then nbMask &&& rm2N v0.val else 0) >>> o.1) &&& 1) +
            (((if modeHasM2 mode then nbMask &&& rm2N v1.val else 0) >>> o.1) &&& 1) +
            (((if modeHasM2 mode then nbMask &&& rm2N v2.val else 0) >>> o.1) &&& 1) +
            (((if modeHasM2 mode then nbMask &&& rm2N v3.val else 0) >>> o.1) &&& 1) +
            (((if modeHasM2 mode then nbMask &&& rm2N v4.val else 0) >>> o.1) &&& 1)
            else 0) = (degQR5 (modeT mode) v0 v1 v2 v3 v4 u4F).1 := by
          have hfst := congrArg Prod.fst hdeg
          cases hm : modeHasM2 mode
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hfst ⊢; exact hfst
          · simp only [hm, ↓reduceIte] at hfst ⊢; exact hfst
        have hr_eq : (((nbMask &&& rm3N v0.val) >>> o.1) &&& 1) + (((nbMask &&& rm3N v1.val) >>> o.1) &&& 1) +
            (((nbMask &&& rm3N v2.val) >>> o.1) &&& 1) + (((nbMask &&& rm3N v3.val) >>> o.1) &&& 1) +
            (((nbMask &&& rm3N v4.val) >>> o.1) &&& 1) = (degQR5 (modeT mode) v0 v1 v2 v3 v4 u4F).2 :=
          congrArg Prod.snd hdeg
        rw [hq_eq, hr_eq]
        exact evalLeafVertexMode_eq_sum mode v0 v1 v2 v3 v4 nbMask bs hbs_nd hbs_mask hbs_cov u4F
      · simp [horb] at heval
    · simp [hstab] at heval

/-! ### Part 5: 3-Level Orbit-Tree Sums (`sumL3`, `sumL2`, `sumL1`) & L4 Chunk Soundness -/

def maskSet2048 (m : Nat) : Finset (Fin 2048) :=
  Finset.univ.filter (fun u : Fin 2048 => m.testBit u.val = true)

def nb0Mask (mode : Nat) (v0 v1 : Fin 2048) : Nat :=
  modeMA mode v0 &&& modeMA mode v1

def nb1Mask (mode : Nat) (v0 v1 r1 : Fin 2048) : Nat :=
  nb0Mask mode v0 v1 &&& modeMA mode r1

def nb2Mask (mode : Nat) (v0 v1 r1 r2 : Fin 2048) : Nat :=
  nb1Mask mode v0 v1 r1 &&& modeMA mode r2

def nb3Mask (mode : Nat) (v0 v1 r1 r2 r3 : Fin 2048) : Nat :=
  nb2Mask mode v0 v1 r1 r2 &&& modeMA mode r3

def sumL3 (mode : Nat) (v0 v1 r1 r2 : Fin 2048) : Nat :=
  ∑ r3 ∈ maskSet2048 (nb2Mask mode v0 v1 r1 r2),
    leafTarget mode v0 v1 r1 r2 r3 (nb3Mask mode v0 v1 r1 r2 r3)

def sumL2 (mode : Nat) (v0 v1 r1 : Fin 2048) : Nat :=
  ∑ r2 ∈ maskSet2048 (nb1Mask mode v0 v1 r1), sumL3 mode v0 v1 r1 r2

def sumL1 (mode : Nat) (v0 v1 : Fin 2048) : Nat :=
  ∑ r1 ∈ maskSet2048 (nb0Mask mode v0 v1), sumL2 mode v0 v1 r1

lemma baseQR5_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 r1 r2 r3 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0)) :
    baseQR5 (modeT mode) v0 v1 (g r1) (g r2) (g r3) =
      baseQR5 (modeT mode) v0 v1 r1 r2 r3 := by
  unfold baseQR5
  simp only [List.foldl_cons, List.foldl_nil, zero_add]
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [modeT_inv_eq hg h0, modeT_inv_eq hg h1, hg.2]
  · simp only [modeT_inv_eq hg h1, modeT_inv_eq hg h0, hg.2]
    ext <;> dsimp <;> omega

lemma leafTarget_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 r1 r2 r3 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0)) :
    leafTarget mode v0 v1 (g r1) (g r2) (g r3) (nb3Mask mode v0 v1 (g r1) (g r2) (g r3)) =
      leafTarget mode v0 v1 r1 r2 r3 (nb3Mask mode v0 v1 r1 r2 r3) := by
  have hdeg : ∀ u : Fin 2048,
      degQR5 (modeT mode) v0 v1 (g r1) (g r2) (g r3) (g u) = degQR5 (modeT mode) v0 v1 r1 r2 r3 u := by
    intro u; unfold degQR5
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [modeT_inv_eq hg h0, modeT_inv_eq hg h1, hg.2]
    · simp only [modeT_inv_eq hg h1, modeT_inv_eq hg h0, hg.2]; ext <;> dsimp <;> omega
  have hnb : ∀ u : Fin 2048,
      (nb3Mask mode v0 v1 (g r1) (g r2) (g r3)).testBit (g u).val =
      (nb3Mask mode v0 v1 r1 r2 r3).testBit u.val := by
    intro u; unfold nb3Mask nb2Mask nb1Mask nb0Mask; simp only [Nat.testBit_and]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [modeMA_inv_eq hg h0, modeMA_inv_eq hg h1, hg.testBit_modeMA, hg.testBit_modeMA, hg.testBit_modeMA]
    · rw [modeMA_inv_eq hg h1, modeMA_inv_eq hg h0, hg.testBit_modeMA, hg.testBit_modeMA, hg.testBit_modeMA,
          Bool.and_comm ((modeMA mode v1).testBit u.val)]
  unfold leafTarget
  dsimp only
  rw [baseQR5_invariant hg v0 v1 r1 r2 r3 h01]
  symm
  apply Finset.sum_nbij g
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [hnb u, hu]
  · intro a _ b _ hab; exact hg.1.1 hab
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨x, rfl⟩ := hg.1.2 y
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
  · intro u _
    apply Finset.sum_nbij g
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; rw [hnb v, hv]
    · intro a _ b _ hab; exact hg.1.1 hab
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      obtain ⟨x, rfl⟩ := hg.1.2 y
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
    · intro v _; rw [hg.2 u v, hdeg u, hdeg v]

lemma sumL3_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 r1 r2 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0)) :
    sumL3 mode v0 v1 (g r1) (g r2) = sumL3 mode v0 v1 r1 r2 := by
  have hnb : ∀ u : Fin 2048,
      (nb2Mask mode v0 v1 (g r1) (g r2)).testBit (g u).val = (nb2Mask mode v0 v1 r1 r2).testBit u.val := by
    intro u; unfold nb2Mask nb1Mask nb0Mask; simp only [Nat.testBit_and]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [modeMA_inv_eq hg h0, modeMA_inv_eq hg h1, hg.testBit_modeMA, hg.testBit_modeMA]
    · rw [modeMA_inv_eq hg h1, modeMA_inv_eq hg h0, hg.testBit_modeMA, hg.testBit_modeMA,
          Bool.and_comm ((modeMA mode v1).testBit u.val)]
  unfold sumL3 maskSet2048
  symm
  apply Finset.sum_nbij g
  · intro r3 hr3; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr3 ⊢; rw [hnb r3, hr3]
  · intro a _ b _ hab; exact hg.1.1 hab
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨x, rfl⟩ := hg.1.2 y
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
  · intro r3 _; exact (leafTarget_invariant hg v0 v1 r1 r2 r3 h01).symm

lemma sumL2_invariant {mode : Nat} {g : Fin 2048 → Fin 2048}
    (hg : IsModeAut mode g) (v0 v1 r1 : Fin 2048)
    (h01 : (g v0 = v0 ∧ g v1 = v1) ∨ (g v0 = v1 ∧ g v1 = v0)) :
    sumL2 mode v0 v1 (g r1) = sumL2 mode v0 v1 r1 := by
  have hnb : ∀ u : Fin 2048,
      (nb1Mask mode v0 v1 (g r1)).testBit (g u).val = (nb1Mask mode v0 v1 r1).testBit u.val := by
    intro u; unfold nb1Mask nb0Mask; simp only [Nat.testBit_and]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [modeMA_inv_eq hg h0, modeMA_inv_eq hg h1, hg.testBit_modeMA]
    · rw [modeMA_inv_eq hg h1, modeMA_inv_eq hg h0, hg.testBit_modeMA,
          Bool.and_comm ((modeMA mode v1).testBit u.val)]
  unfold sumL2 maskSet2048
  symm
  apply Finset.sum_nbij g
  · intro r2 hr2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr2 ⊢; rw [hnb r2, hr2]
  · intro a _ b _ hab; exact hg.1.1 hab
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨x, rfl⟩ := hg.1.2 y
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
  · intro r2 _; exact (sumL3_invariant hg v0 v1 r1 r2 h01).symm

/-- Exact soundness of `evalL2NodeL4`! -/
theorem evalL2NodeL4_eq (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (v0 v1 r1 : Fin 2048) (usedC1 : Nat)
    (hcoset : useCoset = true → mode = 0 ∧ CosetCovered usedC1 [v0, v1, r1])
    (node : L2NodeL4) (val : Nat)
    (heval : evalL2NodeL4 prim (modeMAN mode) mode useCoset v0.val v1.val r1.val
      (nb1Mask mode v0 v1 r1) usedC1 node = some val) :
    ∃ h2 : node.r2 < 2048, val = node.m2 * sumL3 mode v0 v1 r1 ⟨node.r2, h2⟩ := by
  unfold evalL2NodeL4 at heval
  by_cases hcond : (node.r2 < 2048 && checkStabN prim v0.val v1.val [r1.val, node.r2] node.words2) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bindNat_eq] at heval
    have hr2_lt : node.r2 < 2048 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
    have hstab : checkStabN prim v0.val v1.val [r1.val, node.r2] node.words2 = true :=
      ((Bool.and_eq_true _ _).mp hcond).2
    set r2F : Fin 2048 := ⟨node.r2, hr2_lt⟩
    have hnb2_eq : nb1Mask mode v0 v1 r1 &&& modeMAN mode node.r2 = nb2Mask mode v0 v1 r1 r2F := by
      change nb1Mask mode v0 v1 r1 &&& modeMAN mode r2F.val = nb2Mask mode v0 v1 r1 r2F
      unfold nb2Mask; rw [modeMAN_eq]
    rw [hnb2_eq] at heval
    set usedC2 := usedC1 ||| (1 <<< cidOfN (node.r2 &&& 1023))
    set canFlip : Nat → Bool :=
      if useCoset then fun u => ((usedC2 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false
    by_cases horb : checkOrbitTreesN prim node.words2 canFlip (nb2Mask mode v0 v1 r1 r2F) node.orbits3 = true
    · simp only [horb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hmatch : ((node.orbits3.map fun o => (o.1, o.2.1)) != (node.leaves3.map fun l => (l.r3, l.m3))) = true
      · simp [hmatch] at heval
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at heval
        have hlist_eq : (node.orbits3.map fun o => (o.1, o.2.1)) = (node.leaves3.map fun l => (l.r3, l.m3)) := by
          cases h1 : ((node.orbits3.map fun o => (o.1, o.2.1)) == (node.leaves3.map fun l => (l.r3, l.m3)))
          · simp [bne, h1] at hmatch
          · exact beq_iff_eq.mp h1
        have hstab_spec := checkStabN_spec prim primFin hprim v0 v1 [r1, r2F] node.words2 hstab
        have hwords_inv : ∀ w ∈ node.words2, ∀ r3 : Fin 2048,
            leafTarget mode v0 v1 r1 r2F (applyWordFin primFin w r3) (nb3Mask mode v0 v1 r1 r2F (applyWordFin primFin w r3)) =
            leafTarget mode v0 v1 r1 r2F r3 (nb3Mask mode v0 v1 r1 r2F r3) := by
          intro w hw r3
          obtain ⟨h01, hfix⟩ := hstab_spec w hw
          have hr1_fix : applyWordFin primFin w r1 = r1 := hfix r1 (by simp)
          have hr2_fix : applyWordFin primFin w r2F = r2F := hfix r2F (by simp)
          have h := leafTarget_invariant (IsModeAut.applyWordFin primFin haut w) v0 v1 r1 r2F r3 h01
          rwa [hr1_fix, hr2_fix] at h
        have hflip_inv : ∀ r3 : Fin 2048, canFlip r3.val = true →
            leafTarget mode v0 v1 r1 r2F (flipBit r3) (nb3Mask mode v0 v1 r1 r2F (flipBit r3)) =
            leafTarget mode v0 v1 r1 r2F r3 (nb3Mask mode v0 v1 r1 r2F r3) := by
          intro r3 hcf
          cases hc : useCoset
          · simp [canFlip, hc] at hcf
          · simp only [canFlip, hc, ↓reduceIte] at hcf
            obtain ⟨hm0, hcov1⟩ := hcoset hc
            subst hm0
            have hcov2 : CosetCovered usedC2 [v0, v1, r1, r2F] := by
              have h := cosetCovered_cons usedC1 r2F [v0, v1, r1] hcov1
              intro v hv; apply h; simp only [List.mem_cons] at hv ⊢; tauto
            obtain ⟨hu_eq, hfix⟩ := flipCoset_fixes_of_not_usedC usedC2 [v0, v1, r1, r2F] hcov2 r3 hcf
            have h0 : flipCoset (cidOf (base2048 r3)) v0 = v0 := hfix v0 (by simp)
            have h1 : flipCoset (cidOf (base2048 r3)) v1 = v1 := hfix v1 (by simp)
            have h1' : flipCoset (cidOf (base2048 r3)) r1 = r1 := hfix r1 (by simp)
            have h2' : flipCoset (cidOf (base2048 r3)) r2F = r2F := hfix r2F (by simp)
            have h := leafTarget_invariant (isAutRedW_flipCoset (cidOf (base2048 r3))).toModeAut0 v0 v1 r1 r2F r3 (Or.inl ⟨h0, h1⟩)
            rwa [h1', h2', hu_eq] at h
        obtain ⟨horb_lt, horb_sum⟩ := sum_mask2048_eq_of_checkOrbitTreesN prim primFin hprim
          node.words2 canFlip (nb2Mask mode v0 v1 r1 r2F) node.orbits3
          (fun r3 => leafTarget mode v0 v1 r1 r2F r3 (nb3Mask mode v0 v1 r1 r2F r3))
          hwords_inv hflip_inv horb
        -- Prove `evalL2NodeL4.go` equals `some (node.m2 * (acc + leaves3 sum))`!
        have hgo : ∀ (ls : List L3LeafN) (acc : Nat),
            (∀ lf ∈ ls, lf.r3 < 2048) →
            evalL2NodeL4.go prim (modeMAN mode) mode useCoset v0.val v1.val r1.val node
              (nb2Mask mode v0 v1 r1 r2F) usedC2 ls acc = some val →
            val = node.m2 * (acc + (ls.map fun lf =>
              if h3 : lf.r3 < 2048 then
                lf.m3 * leafTarget mode v0 v1 r1 r2F ⟨lf.r3, h3⟩ (nb3Mask mode v0 v1 r1 r2F ⟨lf.r3, h3⟩)
              else 0).sum) := by
          intro ls
          induction ls with
          | nil =>
            intro acc _ h
            have hv : node.m2 * acc = val := Option.some.inj h
            rw [← hv, List.map_nil, List.sum_nil, add_zero]
          | cons lf rest ih =>
            intro acc hlt h
            unfold evalL2NodeL4.go at h
            simp only [bindNat_eq] at h
            have h3 : lf.r3 < 2048 := hlt lf (List.mem_cons_self ..)
            set r3F : Fin 2048 := ⟨lf.r3, h3⟩
            have hnb3_eq : nb2Mask mode v0 v1 r1 r2F &&& modeMAN mode lf.r3 = nb3Mask mode v0 v1 r1 r2F r3F := by
              change nb2Mask mode v0 v1 r1 r2F &&& modeMAN mode r3F.val = nb3Mask mode v0 v1 r1 r2F r3F
              unfold nb3Mask; rw [modeMAN_eq]
            rw [hnb3_eq] at h
            match hl4 : evalLeafL4Mode prim mode useCoset
                (if useCoset = true then usedC2 ||| 1 <<< cidOfN (lf.r3 &&& 1023) else 0)
                v0.val v1.val r1.val node.r2 lf.r3 (nb3Mask mode v0 v1 r1 r2F r3F) lf.words3 lf.orbits4 with
            | none => rw [hl4] at h; cases h
            | some v =>
              rw [hl4] at h
              have hv_eq := evalLeafL4Mode_eq prim primFin mode useCoset
                (if useCoset = true then usedC2 ||| 1 <<< cidOfN (lf.r3 &&& 1023) else 0)
                hprim haut v0 v1 r1 r2F r3F (nb3Mask mode v0 v1 r1 r2F r3F)
                (fun g hg h01 h1' h2' h3' x => nbMask5_invariant hg v0 v1 r1 r2F r3F h01 h1' h2' h3' x)
                (fun hc => by
                  obtain ⟨hm0, hcov1⟩ := hcoset hc
                  refine ⟨hm0, ?_⟩
                  rw [if_pos hc]
                  have hcov2 : CosetCovered usedC2 [v0, v1, r1, r2F] := by
                    have hh := cosetCovered_cons usedC1 r2F [v0, v1, r1] hcov1
                    intro w hw; apply hh
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
                    rcases hw with rfl | rfl | rfl | rfl <;> simp
                  have hh := cosetCovered_cons usedC2 r3F [v0, v1, r1, r2F] hcov2
                  intro w hw; apply hh
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
                  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp)
                lf.words3 lf.orbits4 v hl4
              have hrest := ih (acc + lf.m3 * v) (fun x hx => hlt x (List.mem_cons_of_mem lf hx)) h
              rw [hrest, hv_eq, List.map_cons, List.sum_cons, dif_pos h3, Nat.add_assoc]
        have hleaves_lt : ∀ lf ∈ node.leaves3, lf.r3 < 2048 := by
          intro lf hlf
          have hmem : (lf.r3, lf.m3) ∈ node.orbits3.map (fun o => (o.1, o.2.1)) := by
            rw [hlist_eq]; exact List.mem_map.mpr ⟨lf, hlf, rfl⟩
          obtain ⟨o, ho, heq⟩ := List.mem_map.mp hmem
          have hr : o.1 = lf.r3 := congrArg Prod.fst heq
          rw [← hr]; exact horb_lt o ho
        have hval := hgo node.leaves3 0 hleaves_lt heval
        rw [zero_add] at hval
        -- Match `(node.leaves3.map ...).sum = (node.orbits3.map ...).sum` via `hlist_eq`!
        have hmap_eq : (node.leaves3.map fun lf =>
            if h3 : lf.r3 < 2048 then
              lf.m3 * leafTarget mode v0 v1 r1 r2F ⟨lf.r3, h3⟩ (nb3Mask mode v0 v1 r1 r2F ⟨lf.r3, h3⟩)
            else 0) =
            (node.orbits3.map fun o =>
            if h3 : o.1 < 2048 then
              o.2.1 • leafTarget mode v0 v1 r1 r2F ⟨o.1, h3⟩ (nb3Mask mode v0 v1 r1 r2F ⟨o.1, h3⟩)
            else 0) := by
          let F : (Nat × Nat) → Nat := fun p =>
            if h3 : p.1 < 2048 then
              p.2 * leafTarget mode v0 v1 r1 r2F ⟨p.1, h3⟩ (nb3Mask mode v0 v1 r1 r2F ⟨p.1, h3⟩)
            else 0
          have h1 : (node.leaves3.map fun lf => F (lf.r3, lf.m3)) = (node.leaves3.map fun l => (l.r3, l.m3)).map F := by
            rw [List.map_map]; rfl
          have h2 : (node.orbits3.map fun o => F (o.1, o.2.1)) = (node.orbits3.map fun o => (o.1, o.2.1)).map F := by
            rw [List.map_map]; rfl
          simpa [F, smul_eq_mul, hlist_eq] using h1.trans (congrArg (List.map F) hlist_eq.symm |>.trans h2.symm)
        refine ⟨hr2_lt, ?_⟩
        rw [hval, hmap_eq]
        exact congrArg (node.m2 * ·) horb_sum.symm
    · simp [horb] at heval
  · simp [hcond] at heval

/-- Exact soundness of `evalL2ChunkL4`! -/
theorem evalL2ChunkL4_eq (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (v0 v1 r1 : Fin 2048) (usedC1 : Nat)
    (hcoset : useCoset = true → mode = 0 ∧ CosetCovered usedC1 [v0, v1, r1])
    (nodes : List L2NodeL4) (val : Nat)
    (heval : evalL2ChunkL4 prim (modeMAN mode) mode useCoset v0.val v1.val r1.val
      (nb1Mask mode v0 v1 r1) usedC1 nodes = some val) :
    (∀ c ∈ nodes, c.r2 < 2048) ∧
    val = (nodes.map fun c => if h2 : c.r2 < 2048 then c.m2 * sumL3 mode v0 v1 r1 ⟨c.r2, h2⟩ else 0).sum := by
  have hgo : ∀ (cs : List L2NodeL4) (acc : Nat),
      evalL2ChunkL4.go prim (modeMAN mode) mode useCoset v0.val v1.val r1.val
        (nb1Mask mode v0 v1 r1) usedC1 cs acc = some val →
      (∀ c ∈ cs, c.r2 < 2048) ∧
      val = acc + (cs.map fun c => if h2 : c.r2 < 2048 then c.m2 * sumL3 mode v0 v1 r1 ⟨c.r2, h2⟩ else 0).sum := by
    intro cs
    induction cs with
    | nil =>
      intro acc h; unfold evalL2ChunkL4.go at h; injection h with hv
      exact ⟨by simp, by simp [hv]⟩
    | cons c rest ih =>
      intro acc h
      unfold evalL2ChunkL4.go at h
      simp only [bindNat_eq] at h
      cases hn : evalL2NodeL4 prim (modeMAN mode) mode useCoset v0.val v1.val r1.val
          (nb1Mask mode v0 v1 r1) usedC1 c with
      | none => simp [hn] at h
      | some v =>
        simp only [hn] at h
        obtain ⟨h2, hv⟩ := evalL2NodeL4_eq prim primFin mode useCoset hprim haut v0 v1 r1 usedC1 hcoset c v hn
        obtain ⟨hrest_lt, hrest_val⟩ := ih (acc + v) h
        refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact h2; exact hrest_lt x hx', ?_⟩
        rw [hrest_val, hv, List.map_cons, List.sum_cons, dif_pos h2, Nat.add_assoc]
  obtain ⟨hlt, hsum⟩ := hgo nodes 0 heval
  exact ⟨hlt, by simpa using hsum⟩

/-- Stitch split chunks (`chunkA ++ chunkB`) seamlessly! -/
theorem evalL2ChunkL4_append (prim : Nat → Nat → Nat) (mA : Nat → Nat) (mode : Nat) (useCoset : Bool)
    (v0 v1 r1 nb1 usedC1 : Nat) (xs ys : List L2NodeL4) (vx vy : Nat)
    (hx : evalL2ChunkL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 xs = some vx)
    (hy : evalL2ChunkL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 ys = some vy) :
    evalL2ChunkL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 (xs ++ ys) = some (vx + vy) := by
  have hgo_shift : ∀ (cs : List L2NodeL4) (a b v : Nat),
      evalL2ChunkL4.go prim mA mode useCoset v0 v1 r1 nb1 usedC1 cs a = some v →
      evalL2ChunkL4.go prim mA mode useCoset v0 v1 r1 nb1 usedC1 cs (b + a) = some (b + v) := by
    intro cs
    induction cs with
    | nil =>
      intro a b v h; unfold evalL2ChunkL4.go at h ⊢; injection h with h; subst h; rfl
    | cons c rest ih =>
      intro a b v h
      unfold evalL2ChunkL4.go at h ⊢
      simp only [bindNat_eq] at h ⊢
      cases hn : evalL2NodeL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 c with
      | none => simp [hn] at h
      | some u =>
        simp only [hn] at h ⊢
        rw [Nat.add_assoc]
        exact ih (a + u) b v h
  have hgo_app : ∀ (as bs : List L2NodeL4) (a va vb : Nat),
      evalL2ChunkL4.go prim mA mode useCoset v0 v1 r1 nb1 usedC1 as a = some va →
      evalL2ChunkL4.go prim mA mode useCoset v0 v1 r1 nb1 usedC1 bs 0 = some vb →
      evalL2ChunkL4.go prim mA mode useCoset v0 v1 r1 nb1 usedC1 (as ++ bs) a = some (va + vb) := by
    intro as
    induction as with
    | nil =>
      intro bs a va vb ha hb
      unfold evalL2ChunkL4.go at ha; injection ha with ha; subst ha
      simpa using hgo_shift bs 0 a vb hb
    | cons c rest ih =>
      intro bs a va vb ha hb
      rw [List.cons_append]
      unfold evalL2ChunkL4.go at ha ⊢
      simp only [bindNat_eq] at ha ⊢
      cases hn : evalL2NodeL4 prim mA mode useCoset v0 v1 r1 nb1 usedC1 c with
      | none => simp [hn] at ha
      | some u =>
        simp only [hn] at ha ⊢
        exact ih bs (a + u) va vb ha hb
  exact hgo_app xs ys 0 vx vy hx hy

/-- Combine `check_L1_*_ok` + chunk theorem → exact `sumL2 mode v0 v1 r1 = val`! -/
theorem sumL2_eq_of_L1_cert (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (v0 v1 r1 : Fin 2048)
    (words1 : List (List Nat)) (orbits2 : List (Nat × Nat × List (Nat × Option Nat)))
    (children2 : List L2NodeL4) (val : Nat)
    (hmode_coset : useCoset = true → mode = 0)
    (hcheck : (r1.val < 2048 && checkStabN prim v0.val v1.val [r1.val] words1 &&
      checkOrbitTreesN prim words1
        (if useCoset then fun u =>
          (((((1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))) |||
             (1 <<< cidOfN (r1.val &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0
         else fun _ => false)
        ((modeMAN mode v0.val &&& modeMAN mode v1.val) &&& modeMAN mode r1.val) orbits2 &&
      ((orbits2.map fun o => (o.1, o.2.1)) == (children2.map fun c => (c.r2, c.m2)))) = true)
    (hchunk : evalL2ChunkL4 prim (modeMAN mode) mode useCoset v0.val v1.val r1.val
      ((modeMAN mode v0.val &&& modeMAN mode v1.val) &&& modeMAN mode r1.val)
      (((1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))) |||
        (1 <<< cidOfN (r1.val &&& 1023)))
      children2 = some val) :
    sumL2 mode v0 v1 r1 = val := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨_, hstab⟩, horb⟩, hmatch⟩ := hcheck
  have hnb1 : (modeMAN mode v0.val &&& modeMAN mode v1.val) &&& modeMAN mode r1.val = nb1Mask mode v0 v1 r1 := by
    unfold nb1Mask nb0Mask; simp only [modeMAN_eq]
  rw [hnb1] at horb hchunk
  set usedC1 := ((1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))) |||
    (1 <<< cidOfN (r1.val &&& 1023))
  have hcov1 : CosetCovered usedC1 [v0, v1, r1] := by
    have h := cosetCovered_cons _ r1 [v0, v1] (cosetCovered_pair v0 v1)
    intro w hw; apply h; simp only [List.mem_cons] at hw ⊢; tauto
  have hstab_spec := checkStabN_spec prim primFin hprim v0 v1 [r1] words1 hstab
  have hwords_inv : ∀ w ∈ words1, ∀ r2 : Fin 2048,
      sumL3 mode v0 v1 r1 (applyWordFin primFin w r2) = sumL3 mode v0 v1 r1 r2 := by
    intro w hw r2
    obtain ⟨h01, hfix⟩ := hstab_spec w hw
    have hr1_fix : applyWordFin primFin w r1 = r1 := hfix r1 (by simp)
    have h := sumL3_invariant (IsModeAut.applyWordFin primFin haut w) v0 v1 r1 r2 h01
    rwa [hr1_fix] at h
  have hflip_inv : ∀ r2 : Fin 2048,
      (if useCoset = true then fun u => ((usedC1 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false) r2.val = true →
      sumL3 mode v0 v1 r1 (flipBit r2) = sumL3 mode v0 v1 r1 r2 := by
    intro r2 hcf
    cases hc : useCoset
    · simp [hc] at hcf
    · simp only [hc, ↓reduceIte] at hcf
      have hm0 := hmode_coset hc; subst hm0
      obtain ⟨hu_eq, hfix⟩ := flipCoset_fixes_of_not_usedC usedC1 [v0, v1, r1] hcov1 r2 hcf
      have h0 : flipCoset (cidOf (base2048 r2)) v0 = v0 := hfix v0 (by simp)
      have h1 : flipCoset (cidOf (base2048 r2)) v1 = v1 := hfix v1 (by simp)
      have h1' : flipCoset (cidOf (base2048 r2)) r1 = r1 := hfix r1 (by simp)
      have h := sumL3_invariant (isAutRedW_flipCoset (cidOf (base2048 r2))).toModeAut0 v0 v1 r1 r2 (Or.inl ⟨h0, h1⟩)
      rwa [h1', hu_eq] at h
  have horb_sum := (sum_mask2048_eq_of_checkOrbitTreesN prim primFin hprim words1
    (if useCoset = true then fun u => ((usedC1 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
    (nb1Mask mode v0 v1 r1) orbits2 (sumL3 mode v0 v1 r1) hwords_inv hflip_inv horb).2
  obtain ⟨_, hval⟩ := evalL2ChunkL4_eq prim primFin mode useCoset hprim haut v0 v1 r1 usedC1
    (fun hc => ⟨hmode_coset hc, hcov1⟩) children2 val hchunk
  rw [sumL2, maskSet2048, horb_sum, hval]
  let F : (Nat × Nat) → Nat := fun p =>
    if h2 : p.1 < 2048 then p.2 * sumL3 mode v0 v1 r1 ⟨p.1, h2⟩ else 0
  have h1 : (orbits2.map fun o => F (o.1, o.2.1)) = (orbits2.map fun o => (o.1, o.2.1)).map F := by rw [List.map_map]; rfl
  have h2 : (children2.map fun c => F (c.r2, c.m2)) = (children2.map fun c => (c.r2, c.m2)).map F := by rw [List.map_map]; rfl
  have hlist : (orbits2.map fun o => if h2 : o.1 < 2048 then o.2.1 • sumL3 mode v0 v1 r1 ⟨o.1, h2⟩ else 0) =
      (children2.map fun c => if h2 : c.r2 < 2048 then c.m2 * sumL3 mode v0 v1 r1 ⟨c.r2, h2⟩ else 0) := by
    simpa [F, smul_eq_mul, hmatch] using h1.trans (congrArg (List.map F) hmatch |>.trans h2.symm)
  rw [hlist]

/-- Combine `check_L0_*_ok` + list of verified `sumL2` values → exact `sumL1 mode v0 v1`! -/
theorem sumL1_eq_of_L0_cert (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (v0 v1 : Fin 2048)
    (words0 : List (List Nat)) (orbits1 : List (Nat × Nat × List (Nat × Option Nat)))
    (l1Specs : List (Nat × Nat))
    (hmode_coset : useCoset = true → mode = 0)
    (hcheck : (v0.val < 2048 && v1.val < 2048 && checkStabN prim v0.val v1.val [] words0 &&
      checkOrbitTreesN prim words0
        (if useCoset then fun u =>
          ((((1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0
         else fun _ => false)
        (modeMAN mode v0.val &&& modeMAN mode v1.val) orbits1 &&
      ((orbits1.map fun o => (o.1, o.2.1)) == l1Specs)) = true) :
    sumL1 mode v0 v1 = (l1Specs.map fun p => if h : p.1 < 2048 then p.2 * sumL2 mode v0 v1 ⟨p.1, h⟩ else 0).sum := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨_, _⟩, hstab⟩, horb⟩, hmatch⟩ := hcheck
  have hnb0 : modeMAN mode v0.val &&& modeMAN mode v1.val = nb0Mask mode v0 v1 := by
    unfold nb0Mask; simp only [modeMAN_eq]
  rw [hnb0] at horb
  set usedC0 := (1 <<< cidOfN (v0.val &&& 1023)) ||| (1 <<< cidOfN (v1.val &&& 1023))
  have hcov0 : CosetCovered usedC0 [v0, v1] := cosetCovered_pair v0 v1
  have hstab_spec := checkStabN_spec prim primFin hprim v0 v1 [] words0 hstab
  have hwords_inv : ∀ w ∈ words0, ∀ r1 : Fin 2048,
      sumL2 mode v0 v1 (applyWordFin primFin w r1) = sumL2 mode v0 v1 r1 := by
    intro w hw r1
    obtain ⟨h01, _⟩ := hstab_spec w hw
    exact sumL2_invariant (IsModeAut.applyWordFin primFin haut w) v0 v1 r1 h01
  have hflip_inv : ∀ r1 : Fin 2048,
      (if useCoset = true then fun u => ((usedC0 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false) r1.val = true →
      sumL2 mode v0 v1 (flipBit r1) = sumL2 mode v0 v1 r1 := by
    intro r1 hcf
    cases hc : useCoset
    · simp [hc] at hcf
    · simp only [hc, ↓reduceIte] at hcf
      have hm0 := hmode_coset hc; subst hm0
      obtain ⟨hu_eq, hfix⟩ := flipCoset_fixes_of_not_usedC usedC0 [v0, v1] hcov0 r1 hcf
      have h0 : flipCoset (cidOf (base2048 r1)) v0 = v0 := hfix v0 (by simp)
      have h1 : flipCoset (cidOf (base2048 r1)) v1 = v1 := hfix v1 (by simp)
      have h := sumL2_invariant (isAutRedW_flipCoset (cidOf (base2048 r1))).toModeAut0 v0 v1 r1 (Or.inl ⟨h0, h1⟩)
      rwa [hu_eq] at h
  have horb_sum := (sum_mask2048_eq_of_checkOrbitTreesN prim primFin hprim words0
    (if useCoset = true then fun u => ((usedC0 >>> cidOfN (u &&& 1023)) &&& 1) == 0 else fun _ => false)
    (nb0Mask mode v0 v1) orbits1 (sumL2 mode v0 v1) hwords_inv hflip_inv horb).2
  rw [sumL1, maskSet2048, horb_sum]
  let F : (Nat × Nat) → Nat := fun p => if h : p.1 < 2048 then p.2 * sumL2 mode v0 v1 ⟨p.1, h⟩ else 0
  have h1 : (orbits1.map fun o => F (o.1, o.2.1)) = (orbits1.map fun o => (o.1, o.2.1)).map F := by rw [List.map_map]; rfl
  have hlist : (orbits1.map fun o => if h : o.1 < 2048 then o.2.1 • sumL2 mode v0 v1 ⟨o.1, h⟩ else 0) =
      l1Specs.map F := by
    simpa [F, smul_eq_mul] using h1.trans (congrArg (List.map F) hmatch)
  rw [hlist]

/-! ### Part 6: Soundness of 5-Level `O^-(10,2)` Orbit-Tree Evaluator (`evalO10TreeN`) -/

def maskSet1024 (m : Nat) : Finset (Fin 1024) :=
  Finset.univ.filter (fun u : Fin 1024 => m.testBit u.val = true)

def o10Sum (adj : Fin 1024 → Nat) : Nat → Nat → Nat
  | 0, nb => pop1024 nb
  | d + 1, nb => ∑ u ∈ maskSet1024 nb, o10Sum adj d (nb &&& adj u)

def o10Depth : O10TreeN → Nat
  | .leaf _ _ => 0
  | .node _ _ _ _ (c :: _) => o10Depth c + 1
  | .node _ _ _ _ [] => 1

def O10UniformDepth (d : Nat) : O10TreeN → Prop
  | .leaf _ _ => d = 0
  | .node _ _ _ _ cs => ∃ d', d = d' + 1 ∧ ∀ c ∈ cs, O10UniformDepth d' c

def o10Root : O10TreeN → Nat × Nat
  | .leaf r m => (r, m)
  | .node r m _ _ _ => (r, m)

lemma o10Sum_invariant (adj : Fin 1024 → Nat) (w : Fin 1024)
    (hadj : ∀ x y : Fin 1024, (adj (refl10 w x)).testBit (refl10 w y).val = (adj x).testBit y.val) :
    ∀ (d : Nat) (nb nb' : Nat),
      (∀ u : Fin 1024, nb'.testBit (refl10 w u).val = nb.testBit u.val) →
      o10Sum adj d nb' = o10Sum adj d nb := by
  intro d
  induction d with
  | zero =>
    intro nb nb' hnb
    unfold o10Sum
    rw [pop1024_eq, pop1024_eq]
    symm
    apply Finset.card_bij (fun u _ => refl10 w u)
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [hnb u, hu]
    · intro a _ b _ hab; exact (refl10_bij w).1 hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨x, rfl⟩ := (refl10_bij w).2 y
      exact ⟨x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hnb x, hy], rfl⟩
  | succ d ih =>
    intro nb nb' hnb
    unfold o10Sum maskSet1024
    symm
    apply Finset.sum_nbij (refl10 w)
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [hnb u, hu]
    · intro a _ b _ hab; exact (refl10_bij w).1 hab
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      obtain ⟨x, rfl⟩ := (refl10_bij w).2 y
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hnb x]⟩, rfl⟩
    · intro u _
      exact (ih (nb &&& adj u) (nb' &&& adj (refl10 w u)) (fun v => by
        simp only [Nat.testBit_and, hnb v, hadj u v])).symm

/-- Exact soundness of `evalO10TreeN` for any reflection-invariant 1024-vertex adjacency mask
    (`blueMask` or `redAllMask`)! -/
theorem evalO10TreeN_eq (adjN : Nat → Nat) (adj : Fin 1024 → Nat)
    (hadjN : ∀ x : Fin 1024, adjN x.val = adj x)
    (hadj_refl : ∀ w : Fin 1024, Q10 w = true →
      ∀ x y : Fin 1024, (adj (refl10 w x)).testBit (refl10 w y).val = (adj x).testBit y.val) :
    ∀ (t : O10TreeN) (d : Nat) (fixed : List (Fin 1024)) (nbPrev val : Nat),
      O10UniformDepth d t →
      (∀ w : Fin 1024, Q10 w = true → (∀ v ∈ fixed, refl10 w v = v) →
        ∀ u : Fin 1024, nbPrev.testBit (refl10 w u).val = nbPrev.testBit u.val) →
      evalO10TreeN adjN (fixed.map Fin.val) nbPrev t = some val →
      ∃ hr : (o10Root t).1 < 1024, val = (o10Root t).2 * o10Sum adj d (nbPrev &&& adj ⟨(o10Root t).1, hr⟩) := by
  suffices hmain : ∀ (d : Nat) (t : O10TreeN) (fixed : List (Fin 1024)) (nbPrev val : Nat),
      O10UniformDepth d t →
      (∀ w : Fin 1024, Q10 w = true → (∀ v ∈ fixed, refl10 w v = v) →
        ∀ u : Fin 1024, nbPrev.testBit (refl10 w u).val = nbPrev.testBit u.val) →
      evalO10TreeN adjN (fixed.map Fin.val) nbPrev t = some val →
      ∃ hr : (o10Root t).1 < 1024, val = (o10Root t).2 * o10Sum adj d (nbPrev &&& adj ⟨(o10Root t).1, hr⟩) from
    fun t d fixed nbPrev val hd hnb hev => hmain d t fixed nbPrev val hd hnb hev
  intro d
  induction d with
  | zero =>
    intro t fixed nbPrev val hd _ heval
    cases t with
    | leaf r m =>
      unfold evalO10TreeN at heval
      by_cases hr : r < 1024
      · simp only [hr, ↓reduceIte, Option.some.injEq] at heval
        refine ⟨hr, ?_⟩
        dsimp only [o10Root]
        rw [← heval, o10Sum, hadjN ⟨r, hr⟩]
      · simp [hr] at heval
    | node _ _ _ _ _ =>
      unfold O10UniformDepth at hd
      rcases hd with ⟨d', h0, _⟩; exact absurd h0 (Nat.succ_ne_zero d').symm
  | succ d' ih =>
    intro t fixed nbPrev val hd hnbPrev heval
    cases t with
    | leaf _ _ =>
      unfold O10UniformDepth at hd
      exact absurd hd (Nat.succ_ne_zero d')
    | node r m reflWs orbits children =>
      unfold O10UniformDepth at hd
      rcases hd with ⟨d'', hdeq, hcs_d⟩
      injection hdeq with hdeq; subst hdeq
      unfold evalO10TreeN at heval
      by_cases hr : r < 1024
      · simp only [hr, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        set rF : Fin 1024 := ⟨r, hr⟩
        by_cases hws : reflWs.all (fun w => w < 1024 && Q10N w && (r :: fixed.map Fin.val).all (fun v => refl10N w v == v)) = true
        · simp only [hws, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bindNat_eq] at heval
          rw [hadjN rF] at heval
          by_cases horb : checkOrbitTrees1024N reflWs (nbPrev &&& adj rF) orbits = true
          · simp only [horb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
            split_ifs at heval with hmatch_raw
            have hne_false : ∀ (a b : List (Nat × Nat)), ¬ ((a != b) = true) → a = b := by
              intro a b h
              cases h1 : (a == b)
              · exact absurd (by simp [bne, h1]) h
              · exact beq_iff_eq.mp h1
            have hlist_eq : (orbits.map fun o => (o.1, o.2.1)) = children.map o10Root :=
              hne_false _ _ hmatch_raw
            have hws_spec : ∀ w ∈ reflWs, ∃ hw : w < 1024,
                Q10 ⟨w, hw⟩ = true ∧ ∀ v ∈ rF :: fixed, refl10 ⟨w, hw⟩ v = v := by
              rw [List.all_eq_true] at hws
              intro w hw
              have h := hws w hw
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
              obtain ⟨⟨hw_lt, hQ⟩, hfix⟩ := h
              refine ⟨hw_lt, hQ, fun v hv => ?_⟩
              rcases List.mem_cons.mp hv with rfl | hv'
              · have h1 := hfix r (List.mem_cons_self ..)
                rw [refl10N_eq ⟨w, hw_lt⟩ rF] at h1; exact Fin.ext h1
              · have h1 := hfix v.val (List.mem_cons_of_mem r (List.mem_map.mpr ⟨v, hv', rfl⟩))
                rw [refl10N_eq ⟨w, hw_lt⟩ v] at h1; exact Fin.ext h1
            have hnb_inv : ∀ w : Fin 1024, Q10 w = true → (∀ v ∈ rF :: fixed, refl10 w v = v) →
                ∀ u : Fin 1024, (nbPrev &&& adj rF).testBit (refl10 w u).val = (nbPrev &&& adj rF).testBit u.val := by
              intro w hQ hfix u
              rw [Nat.testBit_and, Nat.testBit_and,
                  hnbPrev w hQ (fun v hv => hfix v (List.mem_cons_of_mem rF hv)) u]
              have hr_fix : refl10 w rF = rF := hfix rF (List.mem_cons_self ..)
              have hadj_r : (adj rF).testBit (refl10 w u).val = (adj rF).testBit u.val := by
                conv_lhs => rw [← hr_fix]
                exact hadj_refl w hQ rF u
              rw [hadj_r]
            have hinv_f : ∀ w ∈ reflWs, ∃ hw : w < 1024, ∀ u : Fin 1024,
                o10Sum adj d' ((nbPrev &&& adj rF) &&& adj (refl10 ⟨w, hw⟩ u)) =
                o10Sum adj d' ((nbPrev &&& adj rF) &&& adj u) := by
              intro w hw
              obtain ⟨hw_lt, hQ, hfix⟩ := hws_spec w hw
              refine ⟨hw_lt, fun u => o10Sum_invariant adj ⟨w, hw_lt⟩ (hadj_refl _ hQ) d' _ _ (fun v => ?_)⟩
              rw [Nat.testBit_and, hnb_inv ⟨w, hw_lt⟩ hQ hfix v, hadj_refl _ hQ u v, ← Nat.testBit_and]
            have horb_sum := (sum_mask1024_eq_of_checkOrbitTrees1024N reflWs (nbPrev &&& adj rF) orbits
              (fun u => o10Sum adj d' ((nbPrev &&& adj rF) &&& adj u)) hinv_f horb).2
            have hgo : ∀ (cs : List O10TreeN) (acc : Nat),
                (∀ c ∈ cs, c ∈ children) →
                evalO10TreeN.go adjN m (r :: fixed.map Fin.val) (nbPrev &&& adj rF) cs acc = some val →
                val = m * (acc + (cs.map fun c =>
                  if h : (o10Root c).1 < 1024 then
                    (o10Root c).2 * o10Sum adj d' ((nbPrev &&& adj rF) &&& adj ⟨(o10Root c).1, h⟩)
                  else 0).sum) := by
              intro cs
              induction cs with
              | nil =>
                intro acc _ h
                have hv : m * acc = val := Option.some.inj h
                rw [← hv, List.map_nil, List.sum_nil, add_zero]
              | cons c rest ih_c =>
                intro acc hsub h
                unfold evalO10TreeN.go at h
                simp only [bindNat_eq] at h
                have hc_mem : c ∈ children := hsub c (List.mem_cons_self ..)
                match hc_ev : evalO10TreeN adjN ((rF :: fixed).map Fin.val) (nbPrev &&& adj rF) c with
                | none => rw [List.map_cons] at hc_ev; rw [hc_ev] at h; cases h
                | some vc =>
                  rw [List.map_cons] at hc_ev; rw [hc_ev] at h
                  obtain ⟨hc_lt, hvc⟩ := ih c (rF :: fixed) (nbPrev &&& adj rF) vc
                    (hcs_d c hc_mem) hnb_inv (by simpa [List.map_cons] using hc_ev)
                  have hrest := ih_c (acc + vc) (fun x hx => hsub x (List.mem_cons_of_mem c hx)) h
                  rw [hrest, hvc, List.map_cons, List.sum_cons, dif_pos hc_lt, Nat.add_assoc]
            have hval := hgo children 0 (fun _ h => h) heval
            rw [zero_add] at hval
            let F : (Nat × Nat) → Nat := fun p =>
              if h : p.1 < 1024 then p.2 * o10Sum adj d' ((nbPrev &&& adj rF) &&& adj ⟨p.1, h⟩) else 0
            have h1 : (children.map fun c => F (o10Root c)) = (children.map o10Root).map F := by rw [List.map_map]; rfl
            have h2 : (orbits.map fun o => F (o.1, o.2.1)) = (orbits.map fun o => (o.1, o.2.1)).map F := by rw [List.map_map]; rfl
            have hmap_eq : (children.map fun c =>
                if h : (o10Root c).1 < 1024 then
                  (o10Root c).2 * o10Sum adj d' ((nbPrev &&& adj rF) &&& adj ⟨(o10Root c).1, h⟩)
                else 0) =
                (orbits.map fun o =>
                if h : o.1 < 1024 then
                  o.2.1 • o10Sum adj d' ((nbPrev &&& adj rF) &&& adj ⟨o.1, h⟩)
                else 0) := by
              simpa [F, smul_eq_mul, hlist_eq] using h1.trans (congrArg (List.map F) hlist_eq.symm |>.trans h2.symm)
            refine ⟨hr, ?_⟩
            dsimp only [o10Root]
            rw [hval, hmap_eq]
            conv_rhs => unfold o10Sum maskSet1024
            exact congrArg (m * ·) horb_sum.symm
          · rw [if_pos (by cases hb : checkOrbitTrees1024N reflWs (nbPrev &&& adj rF) orbits; rfl; exact absurd hb horb)] at heval; cases heval
        · rw [if_pos (by cases hb : (reflWs.all fun w => w < 1024 && Q10N w && (r :: fixed.map Fin.val).all fun v => refl10N w v == v); rfl; exact absurd hb hws)] at heval; cases heval
      · simp [hr] at heval

end RamseyK7
