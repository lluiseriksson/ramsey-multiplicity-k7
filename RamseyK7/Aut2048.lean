import RamseyK7.VO10Geom2048
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Verified Automorphisms of `W2048_bd` and Bitmask-Spanning-Tree Orbit Verifiers

Provides:
1. Linear `O^-(10,2)` reflections `refl10`, coordinate permutations `swapPair`, `flipPair`.
2. Automorphism predicates `IsAut2048` (full `W2048_bd` graphon) and `IsAutRedW` (`edgeTypeRedNoF`).
3. General `W0`-coset lifting theorem `isAut2048_of_liftedLinear` (verified in 256 coset-rep checks).
4. Complete verified primitive automorphism suite:
   - `flipBit`, `swapW w`, `transL t` (vertex transitivity on `L`), `permLR` / `permLRInv` (`L ↔ R`),
   - 14 lifted involution generators `prim2048 (i : Fin 14)`,
   - `wRefl w`, `wSwapPair p`, `wFlipPair p`, `flipCoset c` for `RedW`.
5. Bitmask-spanning-tree orbit verifiers `checkOrbitTrees2048` and `checkOrbitTrees1024`
   with full soundness proofs `sum_mask2048_eq_of_orbitTrees` and `sum_mask1024_eq_of_orbitTrees`.
-/

namespace RamseyK7

set_option exponentiation.threshold 4096

open Finset BigOperators

/-! ### Part 1: Linear Maps on `Fin 1024` -/

lemma refl10_linear (w x y : Fin 1024) : refl10 w (xor10 x y) = xor10 (refl10 w x) (refl10 w y) := by
  unfold refl10
  rw [B10_xor_left]
  cases hx : B10 x w <;> cases hy : B10 y w <;> simp
  · rw [xor10_assoc]
  · rw [xor10_comm x y, xor10_assoc, xor10_comm y (xor10 x w)]
  · rw [xor10_assoc, xor10_comm w (xor10 y w), xor10_assoc, xor10_self, xor10_zero]

lemma refl10_invol (w x : Fin 1024) : refl10 w (refl10 w x) = x := by
  unfold refl10
  by_cases h : B10 x w = true
  · simp [h, B10_xor_left, B10_self, xor10_assoc, xor10_self, xor10_zero]
  · simp [h]

lemma refl10_bij (w : Fin 1024) : Function.Bijective (refl10 w) :=
  Function.Involutive.bijective (refl10_invol w)

lemma refl10_Q10 (w : Fin 1024) (hw : Q10 w = true) (x : Fin 1024) : Q10 (refl10 w x) = Q10 x := by
  unfold refl10
  by_cases h : B10 x w = true
  · simp [h, Q10_xor, hw]
  · simp [h]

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

lemma bit10_swapTwoBits (i j : Fin 10) (x : Fin 1024) (k : Nat) :
    bit10 (swapTwoBits i j x) k =
      if k = i.val then bit10 x j.val else if k = j.val then bit10 x i.val else bit10 x k := by
  unfold swapTwoBits bit10
  by_cases heq : (x.val.testBit i.val == x.val.testBit j.val) = true
  · rw [if_pos heq]
    have h := beq_iff_eq.mp heq
    split_ifs with h1 h2
    · subst h1; exact h
    · subst h2; exact h.symm
    · rfl
  · rw [if_neg heq]
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_or, testBit_one_shl, testBit_one_shl]
    have hne : x.val.testBit i.val ≠ x.val.testBit j.val := fun h => heq (beq_iff_eq.mpr h)
    split_ifs with h1 h2
    · subst h1; cases hi : x.val.testBit i.val <;> cases hj : x.val.testBit j.val <;> simp_all
    · subst h2; cases hi : x.val.testBit i.val <;> cases hj : x.val.testBit j.val <;> simp_all
    · simp [h1, h2]

lemma swapTwoBits_linear (i j : Fin 10) (x y : Fin 1024) :
    swapTwoBits i j (xor10 x y) = xor10 (swapTwoBits i j x) (swapTwoBits i j y) := by
  ext; apply Nat.eq_of_testBit_eq; intro k
  change bit10 (swapTwoBits i j (xor10 x y)) k = bit10 (xor10 (swapTwoBits i j x) (swapTwoBits i j y)) k
  rw [bit10_xor10, bit10_swapTwoBits, bit10_swapTwoBits, bit10_swapTwoBits]
  split_ifs <;> exact bit10_xor10 x y _

lemma swapTwoBits_invol (i j : Fin 10) (x : Fin 1024) :
    swapTwoBits i j (swapTwoBits i j x) = x := by
  ext; apply Nat.eq_of_testBit_eq; intro k
  change bit10 (swapTwoBits i j (swapTwoBits i j x)) k = bit10 x k
  rw [bit10_swapTwoBits]
  split_ifs with h1 h2
  · subst h1; rw [bit10_swapTwoBits]; by_cases hij : j.val = i.val <;> simp [hij]
  · subst h2; rw [bit10_swapTwoBits]; simp
  · rw [bit10_swapTwoBits]; simp [h1, h2]

lemma swapPair_linear (p : Fin 3) (x y : Fin 1024) :
    swapPair p (xor10 x y) = xor10 (swapPair p x) (swapPair p y) := by
  unfold swapPair; rw [swapTwoBits_linear, swapTwoBits_linear]

lemma swapPair_invol (p : Fin 3) (x : Fin 1024) : swapPair p (swapPair p x) = x := by
  ext; apply Nat.eq_of_testBit_eq; intro k
  unfold swapPair
  change bit10 (swapTwoBits _ _ (swapTwoBits _ _ (swapTwoBits _ _ (swapTwoBits _ _ x)))) k = bit10 x k
  simp only [bit10_swapTwoBits]
  by_cases h0 : k = 2 * p.val <;> by_cases h1 : k = 2 * p.val + 1 <;>
  by_cases h2 : k = 2 * p.val + 2 <;> by_cases h3 : k = 2 * p.val + 3 <;>
  simp [h0, h1, h2, h3]

lemma swapPair_bij (p : Fin 3) : Function.Bijective (swapPair p) :=
  Function.Involutive.bijective (swapPair_invol p)

lemma flipPair_linear (p : Fin 4) (x y : Fin 1024) :
    flipPair p (xor10 x y) = xor10 (flipPair p x) (flipPair p y) :=
  swapTwoBits_linear _ _ x y

lemma flipPair_invol (p : Fin 4) (x : Fin 1024) : flipPair p (flipPair p x) = x :=
  swapTwoBits_invol _ _ x

lemma flipPair_bij (p : Fin 4) : Function.Bijective (flipPair p) :=
  Function.Involutive.bijective (flipPair_invol p)

/-! ### Part 2: Automorphism Predicates and General `W0`-Coset Lifting Theorem -/

/-- Full automorphism of the 2048-vertex unified boundary graphon `W2048_bd`. -/
def IsAut2048 (g : Fin 2048 → Fin 2048) : Prop :=
  Function.Bijective g ∧ ∀ u v : Fin 2048, edgeTypeRed (g u) (g v) = edgeTypeRed u v

/-- Automorphism of the `F`-dropped graph `edgeTypeRedNoF` (used for `RedW`). -/
def IsAutRedW (g : Fin 2048 → Fin 2048) : Prop :=
  Function.Bijective g ∧ ∀ u v : Fin 2048, edgeTypeRedNoF (g u) (g v) = edgeTypeRedNoF u v

lemma IsAut2048.preserves_blue {g : Fin 2048 → Fin 2048} (hg : IsAut2048 g) (u v : Fin 2048) :
    edgeTypeBlue (g u) (g v) = edgeTypeBlue u v := by
  unfold edgeTypeBlue; rw [hg.2 u v]

lemma IsAut2048.toRedW {g : Fin 2048 → Fin 2048} (hg : IsAut2048 g) : IsAutRedW g :=
  ⟨hg.1, fun u v => by unfold edgeTypeRedNoF; rw [hg.2 u v]⟩

lemma IsAut2048.id : IsAut2048 id := ⟨Function.bijective_id, fun _ _ => rfl⟩
lemma IsAut2048.comp {f g} (hf : IsAut2048 f) (hg : IsAut2048 g) : IsAut2048 (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun u v => by simp [hf.2, hg.2]⟩

lemma IsAutRedW.id : IsAutRedW id := ⟨Function.bijective_id, fun _ _ => rfl⟩
lemma IsAutRedW.comp {f g} (hf : IsAutRedW f) (hg : IsAutRedW g) : IsAutRedW (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun u v => by simp [hf.2, hg.2]⟩

lemma liftLinear_bij (L : Fin 1024 → Fin 1024) (hL : Function.Bijective L) (maskH : Nat) :
    Function.Bijective (liftLinear L maskH) := by
  constructor
  · intro u v h
    have hb : L (base2048 u) = L (base2048 v) := by
      have := congrArg base2048 h; simpa [liftLinear, base2048_mk2048] using this
    have hbase : base2048 u = base2048 v := hL.1 hb
    have hl : xor (layer2048 u) (maskH.testBit (base2048 u).val) =
              xor (layer2048 v) (maskH.testBit (base2048 v).val) := by
      have := congrArg layer2048 h; simpa [liftLinear, layer2048_mk2048] using this
    rw [hbase] at hl
    have hlay : layer2048 u = layer2048 v := by
      have hx : ∀ a b k : Bool, xor a k = xor b k → a = b := by decide
      exact hx _ _ _ hl
    rw [← mk2048_layer_base u, ← mk2048_layer_base v, hlay, hbase]
  · intro v
    obtain ⟨x, hx⟩ := hL.2 (base2048 v)
    refine ⟨mk2048 (xor (layer2048 v) (maskH.testBit x.val)) x, ?_⟩
    unfold liftLinear
    rw [layer2048_mk2048, base2048_mk2048, hx]
    have hxx : xor (xor (layer2048 v) (maskH.testBit x.val)) (maskH.testBit x.val) = layer2048 v := by
      cases layer2048 v <;> cases maskH.testBit x.val <;> rfl
    rw [hxx, mk2048_layer_base]

/-- Explicit 64 `W0`-coset representatives of `L = {x : part10 x = false}` and 4 `W0`-coset representatives of `F`. -/
def LReps : List (Fin 1024) :=
  [0, 3, 4, 7, 16, 19, 20, 23, 64, 67, 68, 71, 80, 83, 84, 87,
   257, 258, 261, 262, 273, 274, 277, 278, 321, 322, 325, 326, 337, 338, 341, 342,
   512, 515, 516, 519, 528, 531, 532, 535, 576, 579, 580, 583, 592, 595, 596, 599,
   769, 770, 773, 774, 785, 786, 789, 790, 833, 834, 837, 838, 849, 850, 853, 854]

def FReps : List (Fin 1024) := [256, 597, 598, 768]

private lemma exists_LRep (x : Fin 1024) (hx : part10 x = false) :
    ∃ c ∈ LReps, inW0 (xor10 x c) = true := by
  have hall : ∀ z : Fin 1024, (part10 z || LReps.any (fun c => inW0 (xor10 z c))) = true :=
    forall_fin1024 (fun z => part10 z || LReps.any (fun c => inW0 (xor10 z c))) (by decide)
  have hz := hall x
  rw [hx, Bool.false_or, List.any_eq_true] at hz
  exact hz

private lemma exists_FRep (f : Fin 1024) (hf : inF f = true) :
    ∃ fr ∈ FReps, inW0 (xor10 f fr) = true := by
  have hmem : f ∈ FList := (mem_FList_iff f).mpr hf
  have hall : FList.all (fun z => FReps.any (fun fr => inW0 (xor10 z fr))) = true := by decide
  rw [List.all_eq_true] at hall
  have hz := hall f hmem
  rw [List.any_eq_true] at hz
  exact hz

private lemma maskH_W0_inv_of_basis (maskH : Nat)
    (hB : ∀ x : Fin 1024, WBasis.all (fun w => maskH.testBit (xor10 x w).val == maskH.testBit x.val) = true) :
    ∀ (x w : Fin 1024), inW0 w = true → maskH.testBit (xor10 x w).val = maskH.testBit x.val := by
  have h15 : ∀ x : Fin 1024, maskH.testBit (xor10 x 15).val = maskH.testBit x.val := fun x => by
    have h := hB x; simp [WBasis] at h; exact h.1
  have h51 : ∀ x : Fin 1024, maskH.testBit (xor10 x 51).val = maskH.testBit x.val := fun x => by
    have h := hB x; simp [WBasis] at h; exact h.2.1
  have h195 : ∀ x : Fin 1024, maskH.testBit (xor10 x 195).val = maskH.testBit x.val := fun x => by
    have h := hB x; simp [WBasis] at h; exact h.2.2
  intro x w hw
  have hmem : w ∈ W0List := (mem_W0List_iff w).mpr hw
  simp only [W0List, WList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [xor10_zero]
  · exact h15 x
  · exact h51 x
  · have : (60 : Fin 1024) = xor10 15 51 := by decide
    rw [this, ← xor10_assoc, h51, h15]
  · exact h195 x
  · have : (204 : Fin 1024) = xor10 15 195 := by decide
    rw [this, ← xor10_assoc, h195, h15]
  · have : (240 : Fin 1024) = xor10 51 195 := by decide
    rw [this, ← xor10_assoc, h195, h51]
  · have : (255 : Fin 1024) = xor10 (xor10 15 51) 195 := by decide
    rw [this, ← xor10_assoc, ← xor10_assoc, h195, h51, h15]

/-- Master lifting theorem: verifies `IsAut2048 (liftLinear L maskH)` from 1D checks + `64 × 4` coset-rep checks!
    Does NOT require `L` to preserve `part10` (handles `swapPair 0` cleanly). -/
theorem isAut2048_of_liftedLinear (L : Fin 1024 → Fin 1024) (maskH : Nat)
    (hlin : ∀ x y, L (xor10 x y) = xor10 (L x) (L y))
    (hbij : Function.Bijective L)
    (hQ : ∀ z, Q10 (L z) = Q10 z)
    (hF : ∀ z, inF (L z) = inF z)
    (hW : ∀ z, inW (L z) = inW z)
    (hH_W : ∀ x : Fin 1024, WBasis.all (fun w => maskH.testBit (xor10 x w).val == maskH.testBit x.val) = true)
    (hH_F : LReps.all (fun c => FReps.all (fun fr =>
      xor (maskH.testBit c.val) (maskH.testBit (xor10 c fr).val) ==
      xor (orientBeta (L c) (L (xor10 c fr))) (betaK3 c (xor10 c fr)))) = true) :
    IsAut2048 (liftLinear L maskH) := by
  have hHW := maskH_W0_inv_of_basis maskH hH_W
  have hL0 : L 0 = 0 := by
    have := hlin 0 0; rw [xor10_self, xor10_self] at this; exact this
  have hLW0 : ∀ w, inW0 w = true → inW0 (L w) = true := by
    intro w hw; unfold inW0 at hw ⊢
    by_cases h0 : w = 0
    · subst h0; rw [hL0]; rfl
    · have hval : (w.val == 0) = false := beq_false_of_ne (fun h => h0 (Fin.ext h))
      rw [hval, Bool.false_or] at hw
      rw [hW w, hw, Bool.or_true]
  have horient_W0 : ∀ (a b w1 w2 : Fin 1024), inW0 w1 = true → inW0 w2 = true →
      orientBeta (xor10 a w1) (xor10 b w2) = orientBeta a b := by
    intro a b w1 w2 hw1 hw2
    unfold orientBeta
    rw [part10_xor, inW0_imp_not_part10 w1 hw1, Bool.xor_false,
        betaK3_xor_inW0_left _ _ _ hw1, betaK3_xor_inW0_right _ _ _ hw2,
        betaK3_xor_inW0_left _ _ _ hw2, betaK3_xor_inW0_right _ _ _ hw1]
  have hcompat_L : ∀ x f : Fin 1024, part10 x = false → inF f = true →
      xor (maskH.testBit x.val) (maskH.testBit (xor10 x f).val) =
      xor (orientBeta (L x) (L (xor10 x f))) (betaK3 x (xor10 x f)) := by
    intro x f hx hf
    obtain ⟨c, hcMem, hcW⟩ := exists_LRep x hx
    obtain ⟨fr, hfrMem, hfrW⟩ := exists_FRep f hf
    set wx := xor10 x c
    set wf := xor10 f fr
    have hx_eq : x = xor10 c wx := by
      dsimp only [wx]; rw [xor10_comm x c, xor10_cancel_left]
    have hf_eq : f = xor10 fr wf := by
      dsimp only [wf]; rw [xor10_comm f fr, xor10_cancel_left]
    have hxf_eq : xor10 x f = xor10 (xor10 c fr) (xor10 wx wf) := by
      rw [hx_eq, hf_eq]
      rw [xor10_assoc, ← xor10_assoc wx fr wf, xor10_comm wx fr, xor10_assoc, ← xor10_assoc c fr]
    have hww : inW0 (xor10 wx wf) = true := inW0_xor wx wf hcW hfrW
    rw [hxf_eq, hx_eq, hHW c wx hcW, hHW (xor10 c fr) (xor10 wx wf) hww]
    rw [hlin c wx, hlin (xor10 c fr) (xor10 wx wf)]
    rw [horient_W0 _ _ _ _ (hLW0 wx hcW) (hLW0 _ hww)]
    rw [betaK3_xor_inW0_left _ _ _ hcW, betaK3_xor_inW0_right _ _ _ hww]
    rw [List.all_eq_true] at hH_F
    have hrow := hH_F c hcMem
    rw [List.all_eq_true] at hrow
    exact beq_iff_eq.mp (hrow fr hfrMem)
  refine ⟨liftLinear_bij L hbij maskH, fun u v => ?_⟩
  unfold edgeTypeRed liftLinear
  simp only [layer2048_mk2048, base2048_mk2048]
  set x := base2048 u; set y := base2048 v
  rw [← hlin x y, hF, hW, hQ]
  by_cases hFz : inF (xor10 x y) = true
  · rw [if_pos hFz, if_pos hFz]
    have hdiff : (xor (layer2048 u) (maskH.testBit x.val) != xor (layer2048 v) (maskH.testBit y.val)) =
        xor (layer2048 u != layer2048 v) (xor (maskH.testBit x.val) (maskH.testBit y.val)) := by
      cases layer2048 u <;> cases layer2048 v <;> cases maskH.testBit x.val <;> cases maskH.testBit y.val <;> rfl
    have horient : xor (maskH.testBit x.val) (maskH.testBit y.val) =
        xor (orientBeta (L x) (L y)) (orientBeta x y) := by
      cases hpx : part10 x
      · have hxy : y = xor10 x (xor10 x y) := (xor10_cancel_left x y).symm
        have hc := hcompat_L x (xor10 x y) hpx hFz
        rw [← hxy] at hc
        simpa [orientBeta, hpx] using hc
      · have hpy : part10 y = false := by
          have hne := inF_imp_part10_ne x y hFz
          cases hpy' : part10 y; rfl; exact False.elim (hne (hpx.trans hpy'.symm))
        have hFy : inF (xor10 y x) = true := by rwa [xor10_comm]
        have hyx : x = xor10 y (xor10 y x) := (xor10_cancel_left y x).symm
        have hc := hcompat_L y (xor10 y x) hpy hFy
        rw [← hyx] at hc
        have hFL : inF (xor10 (L x) (L y)) = true := by rw [← hlin, hF]; exact hFz
        have hsymL : orientBeta (L y) (L x) = orientBeta (L x) (L y) :=
          (orientBeta_symm_of_inF (L x) (L y) hFL).symm
        rw [hsymL] at hc
        simpa [orientBeta, hpx, Bool.xor_comm] using hc
    rw [hdiff, horient]
    have hb : ∀ d o1 o2 : Bool, (xor d (xor o1 o2) == o1) = (d == o2) := by decide
    rw [hb]
  · rw [if_neg hFz, if_neg hFz]
    by_cases hWz : inW (xor10 x y) = true
    · rw [if_pos hWz, if_pos hWz]
      have hW0z : inW0 (xor10 x y) = true := by unfold inW0; rw [hWz, Bool.or_true]
      have hheq : maskH.testBit y.val = maskH.testBit x.val := by
        have hy : y = xor10 x (xor10 x y) := (xor10_cancel_left x y).symm
        rw [hy]; exact hHW x (xor10 x y) hW0z
      rw [hheq]
      have hd : ∀ a b h : Bool, (xor a h != xor b h) = (a != b) := by decide
      rw [hd]
    · rw [if_neg hWz, if_neg hWz]

/-! ### Part 3: Concrete Verified Automorphisms of `W2048_bd` -/

lemma flipBit_invol (u : Fin 2048) : flipBit (flipBit u) = u := by
  unfold flipBit; rw [layer2048_mk2048, base2048_mk2048, Bool.not_not, mk2048_layer_base]

lemma isAut2048_flipBit : IsAut2048 flipBit := by
  refine ⟨Function.Involutive.bijective flipBit_invol, fun u v => ?_⟩
  unfold edgeTypeRed flipBit
  simp only [layer2048_mk2048, base2048_mk2048]
  have hd : ∀ a b : Bool, ((!a) != (!b)) = (a != b) := by decide
  rw [hd]

lemma swapW_invol (w : Fin 1024) (u : Fin 2048) : swapW w (swapW w u) = u := by
  unfold swapW
  rw [layer2048_mk2048, base2048_mk2048, Bool.not_not, xor10_assoc, xor10_self, xor10_zero, mk2048_layer_base]

lemma isAut2048_swapW (w : Fin 1024) (hw : inW w = true) : IsAut2048 (swapW w) := by
  have hw0 : inW0 w = true := by unfold inW0; rw [hw, Bool.or_true]
  refine ⟨Function.Involutive.bijective (swapW_invol w), fun u v => ?_⟩
  unfold edgeTypeRed swapW
  simp only [layer2048_mk2048, base2048_mk2048]
  have hxor : xor10 (xor10 (base2048 u) w) (xor10 (base2048 v) w) = xor10 (base2048 u) (base2048 v) := by
    rw [xor10_assoc, xor10_comm w (xor10 (base2048 v) w), xor10_assoc, xor10_self, xor10_zero]
  have hd : ∀ a b : Bool, ((!a) != (!b)) = (a != b) := by decide
  have ho : orientBeta (xor10 (base2048 u) w) (xor10 (base2048 v) w) = orientBeta (base2048 u) (base2048 v) := by
    unfold orientBeta
    rw [part10_xor, inW0_imp_not_part10 w hw0, Bool.xor_false,
        betaK3_xor_inW0_left _ _ _ hw0, betaK3_xor_inW0_right _ _ _ hw0,
        betaK3_xor_inW0_left _ _ _ hw0, betaK3_xor_inW0_right _ _ _ hw0]
  rw [hxor, hd, ho]

lemma transL_bij (t : Fin 1024) : Function.Bijective (transL t) := by
  have hbijX : Function.Bijective (fun x => xor10 x t) :=
    Function.Involutive.bijective (fun x => by rw [xor10_assoc, xor10_self, xor10_zero])
  constructor
  · intro u v h
    have hb : xor10 (base2048 u) t = xor10 (base2048 v) t := by
      have := congrArg base2048 h; simpa [transL, base2048_mk2048] using this
    have hbase := hbijX.1 hb
    have hl := congrArg layer2048 h
    simp only [transL, layer2048_mk2048, hbase] at hl
    have hlay : layer2048 u = layer2048 v := by
      revert hl; generalize (if (!part10 (base2048 v)) = true then betaK3 (base2048 v) t else xor (betaK3 t (base2048 v)) (betaK3 t t)) = k
      cases layer2048 u <;> cases layer2048 v <;> cases k <;> simp
    rw [← mk2048_layer_base u, ← mk2048_layer_base v, hlay, hbase]
  · intro v
    set x := xor10 (base2048 v) t
    set h := if !part10 x then betaK3 x t else xor (betaK3 t x) (betaK3 t t)
    refine ⟨mk2048 (xor (layer2048 v) h) x, ?_⟩
    unfold transL
    dsimp only
    rw [layer2048_mk2048, base2048_mk2048]
    have hxt : xor10 x t = base2048 v := by dsimp [x]; rw [xor10_assoc, xor10_self, xor10_zero]
    have hhh : xor (xor (layer2048 v) h) h = layer2048 v := by
      cases layer2048 v <;> cases h <;> rfl
    rw [hxt, hhh, mk2048_layer_base]

lemma isAut2048_transL (t : Fin 1024) (ht : part10 t = false) : IsAut2048 (transL t) := by
  refine ⟨transL_bij t, fun u v => ?_⟩
  unfold edgeTypeRed transL
  simp only [layer2048_mk2048, base2048_mk2048]
  set x := base2048 u; set y := base2048 v
  set hx := if !part10 x then betaK3 x t else xor (betaK3 t x) (betaK3 t t)
  set hy := if !part10 y then betaK3 y t else xor (betaK3 t y) (betaK3 t t)
  have hxor : xor10 (xor10 x t) (xor10 y t) = xor10 x y := by
    rw [xor10_assoc, xor10_comm t (xor10 y t), xor10_assoc, xor10_self, xor10_zero]
  rw [hxor]
  by_cases hF : inF (xor10 x y) = true
  · rw [if_pos hF, if_pos hF]
    have hdiff : (xor (layer2048 u) hx != xor (layer2048 v) hy) =
        xor (layer2048 u != layer2048 v) (xor hx hy) := by
      cases layer2048 u <;> cases layer2048 v <;> cases hx <;> cases hy <;> rfl
    have horient : xor hx hy = xor (orientBeta (xor10 x t) (xor10 y t)) (orientBeta x y) := by
      unfold orientBeta
      rw [part10_xor, ht, Bool.xor_false]
      have hne := inF_imp_part10_ne x y hF
      cases hpx : part10 x <;> cases hpy : part10 y
      · exact False.elim (hne (hpx.trans hpy.symm))
      · dsimp only [hx, hy]; rw [hpx, hpy]
        simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          betaK3_xor_left, betaK3_xor_right]
        generalize betaK3 x y = b0; generalize betaK3 x t = b1
        generalize betaK3 t y = b2; generalize betaK3 t t = b3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      · dsimp only [hx, hy]; rw [hpx, hpy]
        simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          betaK3_xor_left, betaK3_xor_right]
        generalize betaK3 y x = b0; generalize betaK3 y t = b1
        generalize betaK3 t x = b2; generalize betaK3 t t = b3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      · exact False.elim (hne (hpx.trans hpy.symm))
    rw [hdiff, horient]
    have hb : ∀ d o1 o2 : Bool, (xor d (xor o1 o2) == o1) = (d == o2) := by decide
    rw [hb]
  · rw [if_neg hF, if_neg hF]
    by_cases hW : inW (xor10 x y) = true
    · rw [if_pos hW, if_pos hW]
      have hw0 : inW0 (xor10 x y) = true := by unfold inW0; rw [hW, Bool.or_true]
      have hxy : y = xor10 x (xor10 x y) := (xor10_cancel_left x y).symm
      have hheq : hy = hx := by
        dsimp only [hx, hy]
        rw [hxy, part10_xor, inW0_imp_not_part10 _ hw0, Bool.xor_false,
            betaK3_xor_inW0_left _ _ _ hw0, betaK3_xor_inW0_right _ _ _ hw0]
      rw [hheq]
      have hd : ∀ a b h : Bool, (xor a h != xor b h) = (a != b) := by decide
      rw [hd]
    · rw [if_neg hW, if_neg hW]

lemma hLR_eq_fin (x : Fin 1024) :
    hLR x = (let gx := refl10 853 x; if !part10 x then betaK3 256 gx else xor (betaK3 gx 256) (betaK3 256 256)) := by
  unfold hLR hLRN refl10 refl10N
  simp only [bindNat_eq]
  change (if !part10 x then betaK3N 256 (if B10N x.val 853 then x.val ^^^ 853 else x.val)
          else xor (betaK3N (if B10N x.val 853 then x.val ^^^ 853 else x.val) 256) (betaK3N 256 256)) = _
  have hB : B10 x 853 = B10N x.val 853 := rfl
  rw [hB]
  by_cases h : B10N x.val 853 = true <;> simp [h, betaK3, xor10]

lemma permLRInv_permLR (u : Fin 2048) : permLRInv (permLR u) = u := by
  unfold permLRInv permLR
  simp only [layer2048_mk2048, base2048_mk2048]
  have hx : refl10 853 (xor10 (xor10 (refl10 853 (base2048 u)) 256) 256) = base2048 u := by
    rw [xor10_assoc, xor10_self, xor10_zero, refl10_invol]
  rw [hx]
  have hl : xor (xor (layer2048 u) (hLR (base2048 u))) (hLR (base2048 u)) = layer2048 u := by
    cases layer2048 u <;> cases hLR (base2048 u) <;> rfl
  rw [hl, mk2048_layer_base]

lemma permLR_permLRInv (v : Fin 2048) : permLR (permLRInv v) = v := by
  unfold permLR permLRInv
  simp only [layer2048_mk2048, base2048_mk2048]
  have hy : xor10 (refl10 853 (refl10 853 (xor10 (base2048 v) 256))) 256 = base2048 v := by
    rw [refl10_invol, xor10_assoc, xor10_self, xor10_zero]
  rw [hy]
  have hl : xor (xor (layer2048 v) (hLR (refl10 853 (xor10 (base2048 v) 256))))
      (hLR (refl10 853 (xor10 (base2048 v) 256))) = layer2048 v := by
    cases layer2048 v <;> cases hLR (refl10 853 (xor10 (base2048 v) 256)) <;> rfl
  rw [hl, mk2048_layer_base]

private lemma refl853_Q10 : ∀ z, Q10 (refl10 853 z) = Q10 z := refl10_Q10 853 (by decide)
private lemma refl853_inF : ∀ z, inF (refl10 853 z) = inF z := fun z =>
  beq_iff_eq.mp (forall_fin1024 (fun i => inF (refl10 853 i) == inF i) (by decide) z)
private lemma refl853_inW : ∀ z, inW (refl10 853 z) = inW z := fun z =>
  beq_iff_eq.mp (forall_fin1024 (fun i => inW (refl10 853 i) == inW i) (by decide) z)
private lemma refl853_part10 : ∀ z, part10 (refl10 853 z) = part10 z := fun z =>
  beq_iff_eq.mp (forall_fin1024 (fun i => part10 (refl10 853 i) == part10 i) (by decide) z)

private lemma refl853_featABC (x : Fin 1024) :
    featA (refl10 853 x) = featA x ∧
    featB (refl10 853 x) = xor (featA x) (featC x) ∧
    featC (refl10 853 x) = xor (featA x) (featB x) := by
  have h := forall_fin1024 (fun i =>
    (featA (refl10 853 i) == featA i) &&
    (featB (refl10 853 i) == xor (featA i) (featC i)) &&
    (featC (refl10 853 i) == xor (featA i) (featB i))) (by decide) x
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma betaK3_refl853 (x y : Fin 1024) : betaK3 (refl10 853 x) (refl10 853 y) = betaK3 y x := by
  have hbeta : ∀ a b : Fin 1024, betaK3 a b =
      xor (featA a && featA b)
      (xor (featA a && featB b)
      (xor (featB a && featB b)
      (xor (featB a && featC b)
           (featC a && featC b)))) := fun _ _ => rfl
  rw [hbeta, hbeta]
  obtain ⟨hAx, hBx, hCx⟩ := refl853_featABC x
  obtain ⟨hAy, hBy, hCy⟩ := refl853_featABC y
  rw [hAx, hBx, hCx, hAy, hBy, hCy]
  generalize featA x = ax; generalize featB x = bx; generalize featC x = cx
  generalize featA y = ay; generalize featB y = by_; generalize featC y = cy
  cases ax <;> cases bx <;> cases cx <;> cases ay <;> cases by_ <;> cases cy <;> rfl

lemma isAut2048_permLR : IsAut2048 permLR := by
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨permLRInv, permLRInv_permLR, permLR_permLRInv⟩, fun u v => ?_⟩
  unfold edgeTypeRed permLR
  simp only [layer2048_mk2048, base2048_mk2048]
  set x := base2048 u; set y := base2048 v
  have hxor : xor10 (xor10 (refl10 853 x) 256) (xor10 (refl10 853 y) 256) = refl10 853 (xor10 x y) := by
    rw [xor10_assoc, xor10_comm (256 : Fin 1024) (xor10 (refl10 853 y) 256),
        xor10_assoc, xor10_self, xor10_zero, refl10_linear]
  rw [hxor, refl853_inF, refl853_inW, refl853_Q10]
  by_cases hF : inF (xor10 x y) = true
  · rw [if_pos hF, if_pos hF]
    have hdiff : (xor (layer2048 u) (hLR x) != xor (layer2048 v) (hLR y)) =
        xor (layer2048 u != layer2048 v) (xor (hLR x) (hLR y)) := by
      cases layer2048 u <;> cases layer2048 v <;> cases hLR x <;> cases hLR y <;> rfl
    have horient : xor (hLR x) (hLR y) =
        xor (orientBeta (xor10 (refl10 853 x) 256) (xor10 (refl10 853 y) 256)) (orientBeta x y) := by
      unfold orientBeta
      simp only [hLR_eq_fin]
      rw [part10_xor, refl853_part10]
      have hp256 : part10 256 = true := by decide
      rw [hp256]
      have hne := inF_imp_part10_ne x y hF
      cases hpx : part10 x <;> cases hpy : part10 y
      · exact False.elim (hne (hpx.trans hpy.symm))
      · simp only [Bool.false_xor, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          betaK3_xor_left, betaK3_xor_right, betaK3_refl853]
        generalize betaK3 x y = b0; generalize betaK3 256 (refl10 853 x) = b1
        generalize betaK3 (refl10 853 y) 256 = b2; generalize betaK3 256 256 = b3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      · simp only [Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          betaK3_xor_left, betaK3_xor_right, betaK3_refl853]
        generalize betaK3 y x = b0; generalize betaK3 (refl10 853 x) 256 = b1
        generalize betaK3 256 (refl10 853 y) = b2; generalize betaK3 256 256 = b3
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
      · exact False.elim (hne (hpx.trans hpy.symm))
    rw [hdiff, horient]
    have hb : ∀ d o1 o2 : Bool, (xor d (xor o1 o2) == o1) = (d == o2) := by decide
    rw [hb]
  · rw [if_neg hF, if_neg hF]
    by_cases hW : inW (xor10 x y) = true
    · rw [if_pos hW, if_pos hW]
      have hw0 : inW0 (xor10 x y) = true := by unfold inW0; rw [hW, Bool.or_true]
      have hxy : y = xor10 x (xor10 x y) := (xor10_cancel_left x y).symm
      have hheq : hLR y = hLR x := by
        simp only [hLR_eq_fin]
        rw [hxy, part10_xor, inW0_imp_not_part10 _ hw0, Bool.xor_false, refl10_linear]
        have hLw0 : inW0 (refl10 853 (xor10 x y)) = true := by
          unfold inW0; rw [refl853_inW, hW, Bool.or_true]
        rw [betaK3_xor_inW0_right _ _ _ hLw0, betaK3_xor_inW0_left _ _ _ hLw0]
      rw [hheq]
      have hd : ∀ a b h : Bool, (xor a h != xor b h) = (a != b) := by decide
      rw [hd]
    · rw [if_neg hW, if_neg hW]

lemma isAut2048_permLRInv : IsAut2048 permLRInv := by
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨permLR, permLR_permLRInv, permLRInv_permLR⟩, fun u v => ?_⟩
  have h := isAut2048_permLR.2 (permLRInv u) (permLRInv v)
  rw [permLR_permLRInv, permLR_permLRInv] at h
  exact h.symm

/-! ### Part 4: The 14 Lifted Involution Primitives of `Stab^+(Q, F, W)` -/

private lemma check1D (L : Fin 1024 → Fin 1024)
    (h : ∀ a : Fin 32, ∀ b : Fin 32,
      let i : Fin 1024 := ⟨32 * a.val + b.val, by omega⟩
      ((Q10 (L i) == Q10 i) && (inF (L i) == inF i) && (inW (L i) == inW i)) = true) :
    (∀ z, Q10 (L z) = Q10 z) ∧ (∀ z, inF (L z) = inF z) ∧ (∀ z, inW (L z) = inW z) := by
  have hall := forall_fin1024 (fun i =>
    (Q10 (L i) == Q10 i) && (inF (L i) == inF i) && (inW (L i) == inW i)) h
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
  · have hz := hall z; simp only [Bool.and_eq_true, beq_iff_eq] at hz; tauto

private lemma aut_base0 : IsAut2048 (liftLinear (swapPair 0) maskH_swap0) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (swapPair 0) (by decide)
  exact isAut2048_of_liftedLinear (swapPair 0) maskH_swap0 (swapPair_linear 0) (swapPair_bij 0)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base1 : IsAut2048 (liftLinear (swapPair 1) 0) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (swapPair 1) (by decide)
  exact isAut2048_of_liftedLinear (swapPair 1) 0 (swapPair_linear 1) (swapPair_bij 1)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base2 : IsAut2048 (liftLinear (swapPair 2) 0) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (swapPair 2) (by decide)
  exact isAut2048_of_liftedLinear (swapPair 2) 0 (swapPair_linear 2) (swapPair_bij 2)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base3 : IsAut2048 (liftLinear (flipPair 0) maskH_flip0) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (flipPair 0) (by decide)
  exact isAut2048_of_liftedLinear (flipPair 0) maskH_flip0 (flipPair_linear 0) (flipPair_bij 0)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base4 : IsAut2048 (liftLinear (flipPair 1) maskH_flip1) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (flipPair 1) (by decide)
  exact isAut2048_of_liftedLinear (flipPair 1) maskH_flip1 (flipPair_linear 1) (flipPair_bij 1)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base5 : IsAut2048 (liftLinear (flipPair 2) maskH_flip2) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (flipPair 2) (by decide)
  exact isAut2048_of_liftedLinear (flipPair 2) maskH_flip2 (flipPair_linear 2) (flipPair_bij 2)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base6 : IsAut2048 (liftLinear (flipPair 3) maskH_flip3) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (flipPair 3) (by decide)
  exact isAut2048_of_liftedLinear (flipPair 3) maskH_flip3 (flipPair_linear 3) (flipPair_bij 3)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base7 : IsAut2048 (liftLinear (refl10 3) maskH_flip0) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 3) (by decide)
  exact isAut2048_of_liftedLinear (refl10 3) maskH_flip0 (refl10_linear 3) (refl10_bij 3)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base8 : IsAut2048 (liftLinear (refl10 63) maskH_refl63) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 63) (by decide)
  exact isAut2048_of_liftedLinear (refl10 63) maskH_refl63 (refl10_linear 63) (refl10_bij 63)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base9 : IsAut2048 (liftLinear (refl10 341) maskH_refl341) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 341) (by decide)
  exact isAut2048_of_liftedLinear (refl10 341) maskH_refl341 (refl10_linear 341) (refl10_bij 341)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base10 : IsAut2048 (liftLinear (refl10 512) maskH_refl512) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 512) (by decide)
  exact isAut2048_of_liftedLinear (refl10 512) maskH_refl512 (refl10_linear 512) (refl10_bij 512)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base11 : IsAut2048 (liftLinear (refl10 527) maskH_refl527) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 527) (by decide)
  exact isAut2048_of_liftedLinear (refl10 527) maskH_refl527 (refl10_linear 527) (refl10_bij 527)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base12 : IsAut2048 (liftLinear (refl10 767) maskH_refl767) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 767) (by decide)
  exact isAut2048_of_liftedLinear (refl10 767) maskH_refl767 (refl10_linear 767) (refl10_bij 767)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)
private lemma aut_base13 : IsAut2048 (liftLinear (refl10 854) maskH_refl854) := by
  obtain ⟨hQ, hF, hW⟩ := check1D (refl10 854) (by decide)
  exact isAut2048_of_liftedLinear (refl10 854) maskH_refl854 (refl10_linear 854) (refl10_bij 854)
    hQ hF hW (forall_fin1024 _ (by decide)) (by decide)

lemma isAut2048_baseAut (idx : Nat) : IsAut2048 (baseAut2048 idx) := by
  match idx with
  | 0 => exact aut_base0
  | 1 => exact aut_base1
  | 2 => exact aut_base2
  | 3 => exact aut_base3
  | 4 => exact aut_base4
  | 5 => exact aut_base5
  | 6 => exact aut_base6
  | 7 => exact aut_base7
  | 8 => exact aut_base8
  | 9 => exact aut_base9
  | 10 => exact aut_base10
  | 11 => exact aut_base11
  | 12 => exact aut_base12
  | 13 => exact aut_base13
  | 14 => exact isAut2048_permLR
  | 15 => exact isAut2048_permLRInv
  | 16 => exact isAut2048_swapW 15 (by decide)
  | 17 => exact isAut2048_swapW 255 (by decide)
  | _ + 18 => exact IsAut2048.id

/-! ### Part 5: Verified `RedW` Automorphisms (`wRefl`, `wSwapPair`, `wFlipPair`, `flipCoset`) -/

lemma isWRefl_preserves_inW (w : Fin 1024) (hw : isWRefl w = true) (z : Fin 1024) :
    inW (refl10 w z) = inW z := by
  unfold isWRefl isWReflN at hw
  simp only [Bool.and_eq_true] at hw
  have h15 : inW0 (refl10 w 15) = true := by
    unfold inW0; have : inW (refl10 w 15) = true := by
      change inWN (refl10 w 15).val = true
      have hrv : (refl10 w 15).val = refl10N w.val 15 := by
        unfold refl10 refl10N B10 xor10; by_cases h : B10N 15 w.val = true <;> simp [h]
      rw [hrv]; exact hw.1.1.2
    rw [this, Bool.or_true]
  have h51 : inW0 (refl10 w 51) = true := by
    unfold inW0; have : inW (refl10 w 51) = true := by
      change inWN (refl10 w 51).val = true
      have hrv : (refl10 w 51).val = refl10N w.val 51 := by
        unfold refl10 refl10N B10 xor10; by_cases h : B10N 51 w.val = true <;> simp [h]
      rw [hrv]; exact hw.1.2
    rw [this, Bool.or_true]
  have h195 : inW0 (refl10 w 195) = true := by
    unfold inW0; have : inW (refl10 w 195) = true := by
      change inWN (refl10 w 195).val = true
      have hrv : (refl10 w 195).val = refl10N w.val 195 := by
        unfold refl10 refl10N B10 xor10; by_cases h : B10N 195 w.val = true <;> simp [h]
      rw [hrv]; exact hw.2
    rw [this, Bool.or_true]
  have hW0_fwd : ∀ x : Fin 1024, inW0 x = true → inW0 (refl10 w x) = true := by
    intro x hx
    have hmem : x ∈ W0List := (mem_W0List_iff x).mpr hx
    simp only [W0List, WList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 : refl10 w 0 = 0 := by unfold refl10; simp [B10_zero_left]
      rw [h0]; rfl
    · exact h15
    · exact h51
    · have : (60 : Fin 1024) = xor10 15 51 := by decide
      rw [this, refl10_linear]; exact inW0_xor _ _ h15 h51
    · exact h195
    · have : (204 : Fin 1024) = xor10 15 195 := by decide
      rw [this, refl10_linear]; exact inW0_xor _ _ h15 h195
    · have : (240 : Fin 1024) = xor10 51 195 := by decide
      rw [this, refl10_linear]; exact inW0_xor _ _ h51 h195
    · have : (255 : Fin 1024) = xor10 (xor10 15 51) 195 := by decide
      rw [this, refl10_linear, refl10_linear]; exact inW0_xor _ _ (inW0_xor _ _ h15 h51) h195
  have h0 : refl10 w 0 = 0 := by unfold refl10; simp [B10_zero_left]
  have hinj0 : ∀ x, refl10 w x = 0 ↔ x = 0 := fun x =>
    ⟨fun h => by have := congrArg (refl10 w) h; rw [refl10_invol, h0] at this; exact this,
     fun h => by rw [h, h0]⟩
  have hW_fwd : ∀ x, inW x = true → inW (refl10 w x) = true := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, inW_zero] at hx; exact Bool.false_ne_true hx
    have hrx0 : refl10 w x ≠ 0 := fun h => hx0 ((hinj0 x).mp h)
    have hrW0 := hW0_fwd x (by unfold inW0; rw [hx, Bool.or_true])
    unfold inW0 at hrW0
    have hval : ((refl10 w x).val == 0) = false := beq_false_of_ne (fun h => hrx0 (Fin.ext h))
    rwa [hval, Bool.false_or] at hrW0
  cases hz : inW z
  · cases hrz : inW (refl10 w z)
    · rfl
    · have := hW_fwd (refl10 w z) hrz; rw [refl10_invol, hz] at this; exact this.symm
  · exact hW_fwd z hz

lemma isAutRedW_wRefl (w : Fin 1024) (hw : isWRefl w = true) : IsAutRedW (wRefl w) := by
  have hQw : Q10 w = true := by
    unfold isWRefl isWReflN at hw; simp only [Bool.and_eq_true] at hw; exact hw.1.1.1
  have hbij : Function.Bijective (wRefl w) := by
    have heq : wRefl w = liftLinear (refl10 w) 0 := funext fun u => by simp [wRefl, liftLinear]
    rw [heq]; exact liftLinear_bij (refl10 w) (refl10_bij w) 0
  refine ⟨hbij, fun u v => ?_⟩
  unfold edgeTypeRedNoF edgeTypeRed wRefl
  simp only [layer2048_mk2048, base2048_mk2048, ← refl10_linear, refl10_Q10 w hQw, isWRefl_preserves_inW w hw]
  set z := xor10 (base2048 u) (base2048 v)
  have h1 : ∀ a : Fin 1024, inF a = true → Q10 a = true ∧ inW a = false := fun a ha =>
    ⟨inF_imp_Q10 a ha, by cases h : inW a; rfl; exact False.elim (Bool.false_ne_true ((inW_imp_not_inF a h).symm.trans ha))⟩
  by_cases hF1 : inF (refl10 w z) = true <;> by_cases hF2 : inF z = true
  · cases (layer2048 u != layer2048 v) <;> cases orientBeta (refl10 w (base2048 u)) (refl10 w (base2048 v)) <;>
    cases orientBeta (base2048 u) (base2048 v) <;> simp [hF1, hF2]
  · obtain ⟨hQ1, hW1⟩ := h1 _ hF1
    rw [refl10_Q10 w hQw] at hQ1; rw [isWRefl_preserves_inW w hw] at hW1
    cases (layer2048 u != layer2048 v) <;> cases orientBeta (refl10 w (base2048 u)) (refl10 w (base2048 v)) <;>
    simp [hF1, hF2, hQ1, hW1]
  · obtain ⟨hQ2, hW2⟩ := h1 _ hF2
    cases (layer2048 u != layer2048 v) <;> cases orientBeta (base2048 u) (base2048 v) <;>
    simp [hF1, hF2, hQ2, hW2]
  · simp [hF1, hF2]

lemma flipCoset_invol (c : Fin 128) (u : Fin 2048) : flipCoset c (flipCoset c u) = u := by
  unfold flipCoset
  by_cases h1 : (cidOf (base2048 u) == c) = true
  · rw [if_pos h1]
    have h2 : (cidOf (base2048 (flipBit u)) == c) = true := by
      unfold flipBit; rwa [base2048_mk2048]
    rw [if_pos h2, flipBit_invol]
  · rw [if_neg h1, if_neg h1]

lemma isAutRedW_flipCoset (c : Fin 128) : IsAutRedW (flipCoset c) := by
  refine ⟨Function.Involutive.bijective (flipCoset_invol c), fun u v => ?_⟩
  have hbase : ∀ w, base2048 (flipCoset c w) = base2048 w := fun w => by
    unfold flipCoset flipBit; split_ifs <;> simp [base2048_mk2048]
  have hlay : ∀ w, layer2048 (flipCoset c w) =
      xor (layer2048 w) (cidOf (base2048 w) == c) := fun w => by
    unfold flipCoset flipBit
    by_cases h : (cidOf (base2048 w) == c) = true
    · simp [h, layer2048_mk2048]
    · simp [h]
  unfold edgeTypeRedNoF edgeTypeRed
  simp only [hbase, hlay]
  set x := base2048 u; set y := base2048 v; set z := xor10 x y
  by_cases hF : inF z = true
  · cases (xor (layer2048 u) (cidOf x == c) != xor (layer2048 v) (cidOf y == c)) <;>
    cases (layer2048 u != layer2048 v) <;> cases orientBeta x y <;> simp [hF]
  · rw [if_neg hF, if_neg hF]
    by_cases hW : inW z = true
    · rw [if_pos hW, if_pos hW]
      have hcid : cidOf x = cidOf y := (cidOf_eq_iff x y).mpr (by unfold inW0; rw [hW, Bool.or_true])
      rw [hcid]
      have hd : ∀ a b h : Bool, (xor a h != xor b h) = (a != b) := by decide
      rw [hd]
    · rw [if_neg hW, if_neg hW]

/-- Base `RedW` primitives: `wRefl w` (for `isWRefl w`), `swapPair 0..2`, `flipPair 0..3`, `swapW 15`. -/
inductive RedWPrim where
  | refl (w : Fin 1024)
  | swap (p : Fin 3)
  | flip (p : Fin 4)
  | swap15
  deriving DecidableEq, Repr

def evalRedWPrim : RedWPrim → Fin 2048 → Fin 2048
  | .refl w => if isWRefl w then wRefl w else id
  | .swap p => liftLinear (swapPair p) 0
  | .flip p => mk2048_flip p
  | .swap15 => swapW 15
where
  mk2048_flip (p : Fin 4) (u : Fin 2048) : Fin 2048 := mk2048 (layer2048 u) (flipPair p (base2048 u))

private lemma isAutRedW_of_linear0 (L : Fin 1024 → Fin 1024)
    (hlin : ∀ x y, L (xor10 x y) = xor10 (L x) (L y))
    (hbij : Function.Bijective L) (hQ : ∀ z, Q10 (L z) = Q10 z) (hW : ∀ z, inW (L z) = inW z) :
    IsAutRedW (fun u => mk2048 (layer2048 u) (L (base2048 u))) := by
  have hbij2 : Function.Bijective (fun u => mk2048 (layer2048 u) (L (base2048 u))) := by
    have heq : (fun u => mk2048 (layer2048 u) (L (base2048 u))) = liftLinear L 0 :=
      funext fun u => by simp [liftLinear]
    rw [heq]; exact liftLinear_bij L hbij 0
  refine ⟨hbij2, fun u v => ?_⟩
  unfold edgeTypeRedNoF edgeTypeRed
  simp only [layer2048_mk2048, base2048_mk2048, ← hlin, hQ, hW]
  set z := xor10 (base2048 u) (base2048 v)
  by_cases hF1 : inF (L z) = true <;> by_cases hF2 : inF z = true
  · cases (layer2048 u != layer2048 v) <;> cases orientBeta (L (base2048 u)) (L (base2048 v)) <;>
    cases orientBeta (base2048 u) (base2048 v) <;> simp [hF1, hF2]
  · have hQ1 := inF_imp_Q10 _ hF1; rw [hQ] at hQ1
    have hW1 : inW z = false := by
      cases hw : inW z; rfl
      have hW1' : inW (L z) = true := by rw [hW, hw]
      exact False.elim (Bool.false_ne_true ((inW_imp_not_inF _ hW1').symm.trans hF1))
    cases (layer2048 u != layer2048 v) <;> cases orientBeta (L (base2048 u)) (L (base2048 v)) <;>
    simp [hF1, hF2, hQ1, hW1]
  · have hQ2 := inF_imp_Q10 _ hF2
    have hW2 : inW z = false := by
      cases hw : inW z; rfl
      exact False.elim (Bool.false_ne_true ((inW_imp_not_inF _ hw).symm.trans hF2))
    cases (layer2048 u != layer2048 v) <;> cases orientBeta (base2048 u) (base2048 v) <;>
    simp [hF1, hF2, hQ2, hW2]
  · simp [hF1, hF2]

private lemma isAutRedW_swap0 : IsAutRedW (liftLinear (swapPair 0) 0) := by
  obtain ⟨hQ, _, hW⟩ := check1D (swapPair 0) (by decide)
  have h := isAutRedW_of_linear0 (swapPair 0) (swapPair_linear 0) (swapPair_bij 0) hQ hW
  have heq : liftLinear (swapPair 0) 0 = (fun u => mk2048 (layer2048 u) (swapPair 0 (base2048 u))) :=
    funext fun u => by simp [liftLinear]
  rwa [heq]
private lemma isAutRedW_flip0 : IsAutRedW (evalRedWPrim.mk2048_flip 0) := by
  obtain ⟨hQ, _, hW⟩ := check1D (flipPair 0) (by decide)
  exact isAutRedW_of_linear0 (flipPair 0) (flipPair_linear 0) (flipPair_bij 0) hQ hW
private lemma isAutRedW_flip1 : IsAutRedW (evalRedWPrim.mk2048_flip 1) := by
  obtain ⟨hQ, _, hW⟩ := check1D (flipPair 1) (by decide)
  exact isAutRedW_of_linear0 (flipPair 1) (flipPair_linear 1) (flipPair_bij 1) hQ hW
private lemma isAutRedW_flip2 : IsAutRedW (evalRedWPrim.mk2048_flip 2) := by
  obtain ⟨hQ, _, hW⟩ := check1D (flipPair 2) (by decide)
  exact isAutRedW_of_linear0 (flipPair 2) (flipPair_linear 2) (flipPair_bij 2) hQ hW
private lemma isAutRedW_flip3 : IsAutRedW (evalRedWPrim.mk2048_flip 3) := by
  obtain ⟨hQ, _, hW⟩ := check1D (flipPair 3) (by decide)
  exact isAutRedW_of_linear0 (flipPair 3) (flipPair_linear 3) (flipPair_bij 3) hQ hW

lemma isAutRedW_evalRedWPrim (g : RedWPrim) : IsAutRedW (evalRedWPrim g) := by
  cases g with
  | refl w =>
    dsimp only [evalRedWPrim]
    split_ifs with hw
    · exact isAutRedW_wRefl w hw
    · exact IsAutRedW.id
  | swap p =>
    dsimp only [evalRedWPrim]
    fin_cases p
    · exact isAutRedW_swap0
    · exact aut_base1.toRedW
    · exact aut_base2.toRedW
  | flip p =>
    dsimp only [evalRedWPrim]
    fin_cases p
    · exact isAutRedW_flip0
    · exact isAutRedW_flip1
    · exact isAutRedW_flip2
    · exact isAutRedW_flip3
  | swap15 => exact (isAut2048_swapW 15 (by decide)).toRedW

/-! ### Part 6: Verified Bitmask-Spanning-Tree Orbit Verifiers (`Fin 2048` & `Fin 1024`) -/

/-- Walk a spanning tree of an orbit inside `nbMask` starting from representative `r`.
    Each edge `(par, oidx)` applies either `gens[gi] par` (when `oidx = some gi`)
    or `flipBit par` (when `oidx = none`, guarded by `canFlip par = true`). -/
def walkOrbit2048 (gens : Array (Fin 2048 → Fin 2048)) (canFlip : Fin 2048 → Bool)
    (nbMask : Nat) (r : Fin 2048) (edges : List (Fin 2048 × Option Nat)) : Option (Nat × Nat) :=
  if !nbMask.testBit r.val then none
  else
    let rec go (es : List (Fin 2048 × Option Nat)) (reached : Nat) (cnt : Nat) : Option (Nat × Nat) :=
      match es with
      | [] => some (reached, cnt)
      | (par, oidx) :: rest =>
        if !reached.testBit par.val then none
        else
          match oidx with
          | none =>
            if !canFlip par then none
            else
              let ch := flipBit par
              if !nbMask.testBit ch.val || reached.testBit ch.val then none
              else go rest (reached ||| (1 <<< ch.val)) (cnt + 1)
          | some gi =>
            if h : gi < gens.size then
              let ch := gens[gi] par
              if !nbMask.testBit ch.val || reached.testBit ch.val then none
              else go rest (reached ||| (1 <<< ch.val)) (cnt + 1)
            else none
    go edges (1 <<< r.val) 1

/-- Check that `orbits` partitions the 2048-bit mask `nbMask` into disjoint certified orbits. -/
def checkOrbitTrees2048 (gens : Array (Fin 2048 → Fin 2048)) (canFlip : Fin 2048 → Bool)
    (nbMask : Nat) (orbits : List (Fin 2048 × Nat × List (Fin 2048 × Option Nat))) : Bool :=
  let rec go (os : List (Fin 2048 × Nat × List (Fin 2048 × Option Nat))) (allReached : Nat) : Bool :=
    match os with
    | [] => allReached == nbMask
    | (r, m, edges) :: rest =>
      match walkOrbit2048 gens canFlip nbMask r edges with
      | none => false
      | some (reached, cnt) =>
        if cnt != m || (allReached &&& reached) != 0 then false
        else go rest (allReached ||| reached)
  go orbits 0

private lemma filter_or_one_shl_2048 (m : Nat) (ch : Fin 2048) (hnew : m.testBit ch.val = false) :
    Finset.univ.filter (fun u : Fin 2048 => (m ||| (1 <<< ch.val)).testBit u.val = true) =
    insert ch (Finset.univ.filter (fun u : Fin 2048 => m.testBit u.val = true)) ∧
    ch ∉ Finset.univ.filter (fun u : Fin 2048 => m.testBit u.val = true) := by
  constructor
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, or_comm]
  · simp [hnew]

private lemma walkOrbit2048_go_spec {β : Type*} [AddCommMonoid β]
    (gens : Array (Fin 2048 → Fin 2048)) (canFlip : Fin 2048 → Bool) (nbMask : Nat)
    (f : Fin 2048 → β) (r : Fin 2048)
    (hgens : ∀ (i : Nat) (hi : i < gens.size) (u : Fin 2048), f (gens[i] u) = f u)
    (hflip : ∀ u : Fin 2048, canFlip u = true → f (flipBit u) = f u)
    (es : List (Fin 2048 × Option Nat)) (reached cnt : Nat)
    (hinv : ∀ u : Fin 2048, reached.testBit u.val = true → f u = f r)
    (hcard : (Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true)).card = cnt)
    (reached' cnt' : Nat)
    (hres : walkOrbit2048.go gens canFlip nbMask es reached cnt = some (reached', cnt')) :
    (∀ u : Fin 2048, reached'.testBit u.val = true → f u = f r) ∧
    (Finset.univ.filter (fun u : Fin 2048 => reached'.testBit u.val = true)).card = cnt' := by
  induction es generalizing reached cnt with
  | nil =>
    unfold walkOrbit2048.go at hres
    injection hres with hpair; injection hpair with hr hc
    subst hr; subst hc; exact ⟨hinv, hcard⟩
  | cons e rest ih =>
    rcases e with ⟨par, oidx⟩
    unfold walkOrbit2048.go at hres
    by_cases hpar : reached.testBit par.val = true
    · simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      cases oidx with
      | none =>
        dsimp only at hres
        by_cases hcf : canFlip par = true
        · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
          set ch := flipBit par
          by_cases hok : (!nbMask.testBit ch.val || reached.testBit ch.val) = true
          · simp [hok] at hres
          · simp only [hok] at hres
            have hnew : reached.testBit ch.val = false := by
              cases hr : reached.testBit ch.val; rfl; simp [hr] at hok
            have hfch : f ch = f r := by rw [hflip par hcf, hinv par hpar]
            obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_2048 reached ch hnew
            apply ih (reached ||| (1 <<< ch.val)) (cnt + 1) ?_ ?_ hres
            · intro u hu
              rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
              rcases hu with hu1 | hu2
              · exact hinv u hu1
              · have : u = ch := Fin.ext hu2; rw [this, hfch]
            · rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
        · simp [hcf] at hres
      | some gi =>
        dsimp only at hres
        by_cases hgi : gi < gens.size
        · simp only [hgi, ↓reduceDIte] at hres
          set ch := gens[gi] par
          by_cases hok : (!nbMask.testBit ch.val || reached.testBit ch.val) = true
          · simp [hok] at hres
          · simp only [hok] at hres
            have hnew : reached.testBit ch.val = false := by
              cases hr : reached.testBit ch.val; rfl; simp [hr] at hok
            have hfch : f ch = f r := by rw [hgens gi hgi par, hinv par hpar]
            obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_2048 reached ch hnew
            apply ih (reached ||| (1 <<< ch.val)) (cnt + 1) ?_ ?_ hres
            · intro u hu
              rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
              rcases hu with hu1 | hu2
              · exact hinv u hu1
              · have : u = ch := Fin.ext hu2; rw [this, hfch]
            · rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
        · simp [hgi] at hres
    · simp [hpar] at hres

/-- Main soundness theorem for `checkOrbitTrees2048`. -/
theorem sum_mask2048_eq_of_orbitTrees {β : Type*} [AddCommMonoid β]
    (gens : Array (Fin 2048 → Fin 2048)) (canFlip : Fin 2048 → Bool)
    (nbMask : Nat) (f : Fin 2048 → β)
    (orbits : List (Fin 2048 × Nat × List (Fin 2048 × Option Nat)))
    (hgens : ∀ (i : Nat) (hi : i < gens.size) (u : Fin 2048), f (gens[i] u) = f u)
    (hflip : ∀ u : Fin 2048, canFlip u = true → f (flipBit u) = f u)
    (hcheck : checkOrbitTrees2048 gens canFlip nbMask orbits = true) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true), f u =
      (orbits.map fun o => o.2.1 • f o.1).sum := by
  have hgo : ∀ (os : List (Fin 2048 × Nat × List (Fin 2048 × Option Nat))) (allReached : Nat),
      checkOrbitTrees2048.go gens canFlip nbMask os allReached = true →
      ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true), f u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true), f u) +
        (os.map fun o => o.2.1 • f o.1).sum := by
    intro os
    induction os with
    | nil =>
      intro allReached h
      unfold checkOrbitTrees2048.go at h
      have heq : allReached = nbMask := beq_iff_eq.mp h
      subst heq; simp
    | cons o rest ih =>
      rcases o with ⟨r, m, edges⟩
      intro allReached h
      unfold checkOrbitTrees2048.go at h
      cases hwalk : walkOrbit2048 gens canFlip nbMask r edges with
      | none => simp [hwalk] at h
      | some rc =>
        rcases rc with ⟨reached, cnt⟩
        simp only [hwalk] at h
        by_cases hbad : (cnt != m || (allReached &&& reached) != 0) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hcnt : cnt = m := by
            cases h1 : (cnt == m)
            · simp [bne, h1] at hbad
            · exact beq_iff_eq.mp h1
          have hdisj : allReached &&& reached = 0 := by
            cases h1 : ((allReached &&& reached) == 0)
            · simp [bne, h1] at hbad
            · exact beq_iff_eq.mp h1
          -- Extract orbit invariance & cardinality from walkOrbit2048
          unfold walkOrbit2048 at hwalk
          by_cases hnb : nbMask.testBit r.val = true
          · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwalk
            have hbase_inv : ∀ u : Fin 2048, (1 <<< r.val).testBit u.val = true → f u = f r := by
              intro u hu; rw [testBit_one_shl, decide_eq_true_eq] at hu; rw [Fin.ext hu]
            have hbase_card : (Finset.univ.filter (fun u : Fin 2048 => (1 <<< r.val).testBit u.val = true)).card = 1 := by
              have hset : Finset.univ.filter (fun u : Fin 2048 => (1 <<< r.val).testBit u.val = true) = {r} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  testBit_one_shl, decide_eq_true_eq, Fin.ext_iff]
              rw [hset, Finset.card_singleton]
            obtain ⟨hinv, hcard⟩ := walkOrbit2048_go_spec gens canFlip nbMask f r hgens hflip
              edges (1 <<< r.val) 1 hbase_inv hbase_card reached cnt hwalk
            have hsum_orb : ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true), f u =
                m • f r := by
              rw [Finset.sum_congr rfl (fun u hu => hinv u (Finset.mem_filter.mp hu).2),
                  Finset.sum_const, hcard, hcnt]
            have hunion : Finset.univ.filter (fun u : Fin 2048 => (allReached ||| reached).testBit u.val = true) =
                Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true) ∪
                Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true) := by
              ext u; simp [Nat.testBit_or]
            have hdisj_set : Disjoint
                (Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true))
                (Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true)) := by
              rw [Finset.disjoint_filter]
              intro u _ h1 h2
              have htb := congrArg (fun n => n.testBit u.val) hdisj
              rw [Nat.testBit_and, Nat.zero_testBit, h1, h2] at htb
              exact Bool.false_ne_true htb.symm
            rw [ih (allReached ||| reached) h, hunion, Finset.sum_union hdisj_set, hsum_orb,
                List.map_cons, List.sum_cons, add_assoc]
          · simp [hnb] at hwalk
  have h0 := hgo orbits 0 hcheck
  have hemp : Finset.univ.filter (fun u : Fin 2048 => (0 : Nat).testBit u.val = true) = ∅ := by
    ext u; simp
  rw [hemp, Finset.sum_empty, zero_add] at h0
  exact h0

/-- 1024-vertex bitmask-spanning-tree orbit verifier (for Piece 1: pure `O^-(10,2)` `R_0` and `B_0`). -/
def walkOrbit1024 (gens : Array (Fin 1024 → Fin 1024))
    (nbMask : Nat) (r : Fin 1024) (edges : List (Fin 1024 × Nat)) : Option (Nat × Nat) :=
  if !nbMask.testBit r.val then none
  else
    let rec go (es : List (Fin 1024 × Nat)) (reached : Nat) (cnt : Nat) : Option (Nat × Nat) :=
      match es with
      | [] => some (reached, cnt)
      | (par, gi) :: rest =>
        if !reached.testBit par.val then none
        else if h : gi < gens.size then
          let ch := gens[gi] par
          if !nbMask.testBit ch.val || reached.testBit ch.val then none
          else go rest (reached ||| (1 <<< ch.val)) (cnt + 1)
        else none
    go edges (1 <<< r.val) 1

def checkOrbitTrees1024 (gens : Array (Fin 1024 → Fin 1024))
    (nbMask : Nat) (orbits : List (Fin 1024 × Nat × List (Fin 1024 × Nat))) : Bool :=
  let rec go (os : List (Fin 1024 × Nat × List (Fin 1024 × Nat))) (allReached : Nat) : Bool :=
    match os with
    | [] => allReached == nbMask
    | (r, m, edges) :: rest =>
      match walkOrbit1024 gens nbMask r edges with
      | none => false
      | some (reached, cnt) =>
        if cnt != m || (allReached &&& reached) != 0 then false
        else go rest (allReached ||| reached)
  go orbits 0

private lemma filter_or_one_shl_1024 (m : Nat) (ch : Fin 1024) (hnew : m.testBit ch.val = false) :
    Finset.univ.filter (fun u : Fin 1024 => (m ||| (1 <<< ch.val)).testBit u.val = true) =
    insert ch (Finset.univ.filter (fun u : Fin 1024 => m.testBit u.val = true)) ∧
    ch ∉ Finset.univ.filter (fun u : Fin 1024 => m.testBit u.val = true) := by
  constructor
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, or_comm]
  · simp [hnew]

private lemma walkOrbit1024_go_spec {β : Type*} [AddCommMonoid β]
    (gens : Array (Fin 1024 → Fin 1024)) (nbMask : Nat)
    (f : Fin 1024 → β) (r : Fin 1024)
    (hgens : ∀ (i : Nat) (hi : i < gens.size) (u : Fin 1024), f (gens[i] u) = f u)
    (es : List (Fin 1024 × Nat)) (reached cnt : Nat)
    (hinv : ∀ u : Fin 1024, reached.testBit u.val = true → f u = f r)
    (hcard : (Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true)).card = cnt)
    (reached' cnt' : Nat)
    (hres : walkOrbit1024.go gens nbMask es reached cnt = some (reached', cnt')) :
    (∀ u : Fin 1024, reached'.testBit u.val = true → f u = f r) ∧
    (Finset.univ.filter (fun u : Fin 1024 => reached'.testBit u.val = true)).card = cnt' := by
  induction es generalizing reached cnt with
  | nil =>
    unfold walkOrbit1024.go at hres
    injection hres with hpair; injection hpair with hr hc
    subst hr; subst hc; exact ⟨hinv, hcard⟩
  | cons e rest ih =>
    rcases e with ⟨par, gi⟩
    unfold walkOrbit1024.go at hres
    by_cases hpar : reached.testBit par.val = true
    · simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hgi : gi < gens.size
      · simp only [hgi, ↓reduceDIte] at hres
        set ch := gens[gi] par
        by_cases hok : (!nbMask.testBit ch.val || reached.testBit ch.val) = true
        · simp [hok] at hres
        · simp only [hok] at hres
          have hnew : reached.testBit ch.val = false := by
            cases hr : reached.testBit ch.val; rfl; simp [hr] at hok
          have hfch : f ch = f r := by rw [hgens gi hgi par, hinv par hpar]
          obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_1024 reached ch hnew
          apply ih (reached ||| (1 <<< ch.val)) (cnt + 1) ?_ ?_ hres
          · intro u hu
            rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
            rcases hu with hu1 | hu2
            · exact hinv u hu1
            · have : u = ch := Fin.ext hu2; rw [this, hfch]
          · rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
      · simp [hgi] at hres
    · simp [hpar] at hres

theorem sum_mask1024_eq_of_orbitTrees {β : Type*} [AddCommMonoid β]
    (gens : Array (Fin 1024 → Fin 1024))
    (nbMask : Nat) (f : Fin 1024 → β)
    (orbits : List (Fin 1024 × Nat × List (Fin 1024 × Nat)))
    (hgens : ∀ (i : Nat) (hi : i < gens.size) (u : Fin 1024), f (gens[i] u) = f u)
    (hcheck : checkOrbitTrees1024 gens nbMask orbits = true) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => nbMask.testBit u.val = true), f u =
      (orbits.map fun o => o.2.1 • f o.1).sum := by
  have hgo : ∀ (os : List (Fin 1024 × Nat × List (Fin 1024 × Nat))) (allReached : Nat),
      checkOrbitTrees1024.go gens nbMask os allReached = true →
      ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => nbMask.testBit u.val = true), f u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true), f u) +
        (os.map fun o => o.2.1 • f o.1).sum := by
    intro os
    induction os with
    | nil =>
      intro allReached h
      unfold checkOrbitTrees1024.go at h
      have heq : allReached = nbMask := beq_iff_eq.mp h
      subst heq; simp
    | cons o rest ih =>
      rcases o with ⟨r, m, edges⟩
      intro allReached h
      unfold checkOrbitTrees1024.go at h
      cases hwalk : walkOrbit1024 gens nbMask r edges with
      | none => simp [hwalk] at h
      | some rc =>
        rcases rc with ⟨reached, cnt⟩
        simp only [hwalk] at h
        by_cases hbad : (cnt != m || (allReached &&& reached) != 0) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hcnt : cnt = m := by
            cases h1 : (cnt == m); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          have hdisj : allReached &&& reached = 0 := by
            cases h1 : ((allReached &&& reached) == 0); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          unfold walkOrbit1024 at hwalk
          by_cases hnb : nbMask.testBit r.val = true
          · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwalk
            have hbase_inv : ∀ u : Fin 1024, (1 <<< r.val).testBit u.val = true → f u = f r := by
              intro u hu; rw [testBit_one_shl, decide_eq_true_eq] at hu; rw [Fin.ext hu]
            have hbase_card : (Finset.univ.filter (fun u : Fin 1024 => (1 <<< r.val).testBit u.val = true)).card = 1 := by
              have hset : Finset.univ.filter (fun u : Fin 1024 => (1 <<< r.val).testBit u.val = true) = {r} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  testBit_one_shl, decide_eq_true_eq, Fin.ext_iff]
              rw [hset, Finset.card_singleton]
            obtain ⟨hinv, hcard⟩ := walkOrbit1024_go_spec gens nbMask f r hgens
              edges (1 <<< r.val) 1 hbase_inv hbase_card reached cnt hwalk
            have hsum_orb : ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true), f u =
                m • f r := by
              rw [Finset.sum_congr rfl (fun u hu => hinv u (Finset.mem_filter.mp hu).2),
                  Finset.sum_const, hcard, hcnt]
            have hunion : Finset.univ.filter (fun u : Fin 1024 => (allReached ||| reached).testBit u.val = true) =
                Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true) ∪
                Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true) := by
              ext u; simp [Nat.testBit_or]
            have hdisj_set : Disjoint
                (Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true))
                (Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true)) := by
              rw [Finset.disjoint_filter]
              intro u _ h1 h2
              have htb := congrArg (fun n => n.testBit u.val) hdisj
              rw [Nat.testBit_and, Nat.zero_testBit, h1, h2] at htb
              exact Bool.false_ne_true htb.symm
            rw [ih (allReached ||| reached) h, hunion, Finset.sum_union hdisj_set, hsum_orb,
                List.map_cons, List.sum_cons, add_assoc]
          · simp [hnb] at hwalk
  have h0 := hgo orbits 0 hcheck
  have hemp : Finset.univ.filter (fun u : Fin 1024 => (0 : Nat).testBit u.val = true) = ∅ := by
    ext u; simp
  rw [hemp, Finset.sum_empty, zero_add] at h0
  exact h0

/-! ### Part 7: Raw-`Nat` Soundness Bridges for `KernelCore` (`applyBasePrimN`, `applyRedWPrimN`, `checkOrbitTreesN`) -/

private lemma shr_and1_eq_testBit (n i : Nat) : ((n >>> i) &&& 1) = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  by_cases h : (n >>> i) % 2 = 1
  · simp [h]
  · have h0 : (n >>> i) % 2 = 0 := by omega
    simp [h0]

private lemma shr_and1_eq_one_iff (n i : Nat) : (((n >>> i) &&& 1) == 1) = n.testBit i := by
  rw [shr_and1_eq_testBit]; cases n.testBit i <;> rfl

private lemma shr_and1_eq_zero_iff (n i : Nat) : (((n >>> i) &&& 1) == 0) = !n.testBit i := by
  rw [shr_and1_eq_testBit]; cases n.testBit i <;> rfl

lemma refl10N_eq (w x : Fin 1024) : refl10N w.val x.val = (refl10 w x).val := by
  unfold refl10N refl10
  by_cases h : B10 x w = true
  · change (if B10 x w then x.val ^^^ w.val else x.val) = _
    simp [h, xor10]
  · change (if B10 x w then x.val ^^^ w.val else x.val) = _
    simp [h]

private lemma swapTwoN_eq (i j : Fin 10) (x : Fin 1024) :
    swapTwoN i.val j.val x.val = (swapTwoBits i j x).val := by
  unfold swapTwoN swapTwoBits bit10
  rw [shr_and1_eq_testBit, shr_and1_eq_testBit]
  cases hx : x.val.testBit i.val <;> cases hy : x.val.testBit j.val <;> rfl

private lemma mk2048_val_eq_or (a : Bool) (x : Fin 1024) :
    (mk2048 a x).val = ((if a then 1 else 0) <<< 10) ||| x.val := by
  unfold mk2048
  cases a
  · simp
  · exact beq_iff_eq.mp (forall_fin1024 (fun i => (1024 + i.val) == ((1 <<< 10) ||| i.val)) (by decide) x)

private lemma testBit_1024 (k : Nat) : (1024 : Nat).testBit k = decide (k = 10) := by
  rw [show (1024 : Nat) = 1 <<< 10 by decide, testBit_one_shl]

private lemma land1024_eq_layer (u : Fin 2048) :
    u.val &&& 1024 = (if layer2048 u then 1 else 0) <<< 10 := by
  unfold layer2048
  have hlt := u.isLt
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_1024]
  by_cases hk : k = 10
  · subst hk
    simp only [decide_true, Bool.and_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : 1024 ≤ u.val
    · have hd : u.val / 1024 % 2 = 1 := by omega
      simp [h, hd, testBit_1024]
    · simp [h]; omega
  · by_cases h : 1024 ≤ u.val <;> simp [h, hk, testBit_1024]

private lemma shr10_eq_layer (u : Fin 2048) :
    u.val >>> 10 = if layer2048 u then 1 else 0 := by
  unfold layer2048; rw [Nat.shiftRight_eq_div_pow]
  have hlt := u.isLt
  by_cases h : 1024 ≤ u.val
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma swapPairN_eq (p : Fin 3) (x : Fin 1024) :
    swapTwoN (2 * p.val) (2 * p.val + 2) (swapTwoN (2 * p.val + 1) (2 * p.val + 3) x.val) =
      (swapPair p x).val := by
  unfold swapPair
  rw [swapTwoN_eq ⟨2 * p.val + 1, by omega⟩ ⟨2 * p.val + 3, by omega⟩,
      swapTwoN_eq ⟨2 * p.val, by omega⟩ ⟨2 * p.val + 2, by omega⟩]

private lemma swapW_val_eq_xor (w : Fin 1024) (u : Fin 2048) :
    u.val ^^^ (1024 + w.val) = (swapW w u).val := by
  have hu : u.val = ((if layer2048 u then 1 else 0) <<< 10) ||| (base2048 u).val := by
    conv_lhs => rw [← mk2048_layer_base u]
    exact mk2048_val_eq_or _ _
  have hw : 1024 + w.val = (1 <<< 10) ||| w.val := mk2048_val_eq_or true w
  unfold swapW
  rw [mk2048_val_eq_or, hu, hw]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  change (((((if layer2048 u then 1 else 0) <<< 10).testBit k || (base2048 u).val.testBit k) ^^
      ((1 <<< 10).testBit k || w.val.testBit k))) =
    (((if !layer2048 u then 1 else 0) <<< 10).testBit k || ((base2048 u).val ^^^ w.val).testBit k)
  rw [Nat.testBit_xor]
  by_cases hk : k < 10
  · have hne : k ≠ 10 := by omega
    cases layer2048 u <;> simp [testBit_1024, hne]
  · have hpow : (1024 : Nat) ≤ 2 ^ k := by
      have : (1024 : Nat) = 2 ^ 10 := by decide
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb0 : (base2048 u).val.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (base2048 u).isLt hpow)
    have hw0 : w.val.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt hpow)
    rw [hb0, hw0]
    cases layer2048 u <;> by_cases h10 : k = 10 <;> simp [testBit_1024, h10]

private lemma liftLinN_eq (L : Fin 1024 → Fin 1024) (g : Nat → Nat)
    (hg : ∀ x : Fin 1024, g x.val = (L x).val) (mH : Nat) (u : Fin 2048) :
    liftLinN g mH u.val = (liftLinear L mH u).val := by
  unfold liftLinN liftLinear
  simp only [bindNat_eq, land1023_eq_base2048, hg, mk2048_val_eq_or, shr10_eq_layer, shr_and1_eq_testBit]
  cases layer2048 u <;> cases mH.testBit (base2048 u).val <;> rfl

lemma applyBasePrimN_eq (idx : Nat) (u : Fin 2048) :
    applyBasePrimN idx u.val = (baseAut2048 idx u).val := by
  match idx with
  | 0 => exact liftLinN_eq (swapPair 0) _ (fun x => swapPairN_eq 0 x) _ u
  | 1 =>
    unfold applyBasePrimN baseAut2048 liftLinear
    simp only [Nat.zero_testBit, Bool.xor_false, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapPairN_eq 1 _
  | 2 =>
    unfold applyBasePrimN baseAut2048 liftLinear
    simp only [Nat.zero_testBit, Bool.xor_false, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapPairN_eq 2 _
  | 3 => exact liftLinN_eq (flipPair 0) _ (fun x => swapTwoN_eq ⟨0, by omega⟩ ⟨1, by omega⟩ x) _ u
  | 4 => exact liftLinN_eq (flipPair 1) _ (fun x => swapTwoN_eq ⟨2, by omega⟩ ⟨3, by omega⟩ x) _ u
  | 5 => exact liftLinN_eq (flipPair 2) _ (fun x => swapTwoN_eq ⟨4, by omega⟩ ⟨5, by omega⟩ x) _ u
  | 6 => exact liftLinN_eq (flipPair 3) _ (fun x => swapTwoN_eq ⟨6, by omega⟩ ⟨7, by omega⟩ x) _ u
  | 7 => exact liftLinN_eq (refl10 3) _ (fun x => refl10N_eq 3 x) _ u
  | 8 => exact liftLinN_eq (refl10 63) _ (fun x => refl10N_eq 63 x) _ u
  | 9 => exact liftLinN_eq (refl10 341) _ (fun x => refl10N_eq 341 x) _ u
  | 10 => exact liftLinN_eq (refl10 512) _ (fun x => refl10N_eq 512 x) _ u
  | 11 => exact liftLinN_eq (refl10 527) _ (fun x => refl10N_eq 527 x) _ u
  | 12 => exact liftLinN_eq (refl10 767) _ (fun x => refl10N_eq 767 x) _ u
  | 13 => exact liftLinN_eq (refl10 854) _ (fun x => refl10N_eq 854 x) _ u
  | 14 =>
    unfold applyBasePrimN baseAut2048 permLR
    simp only [bindNat_eq, land1023_eq_base2048, mk2048_val_eq_or, shr10_eq_layer]
    have hrefl : refl10N 853 (base2048 u).val = (refl10 853 (base2048 u)).val := refl10N_eq 853 (base2048 u)
    have hgx : (refl10 853 (base2048 u)).val ^^^ 256 = (xor10 (refl10 853 (base2048 u)) 256).val := rfl
    have hh : hLRN (base2048 u).val = hLR (base2048 u) := rfl
    rw [hrefl, hgx, hh]
    cases layer2048 u <;> cases hLR (base2048 u) <;> rfl
  | 15 =>
    unfold applyBasePrimN baseAut2048 permLRInv
    simp only [bindNat_eq, land1023_eq_base2048, mk2048_val_eq_or, shr10_eq_layer]
    have hx : (base2048 u).val ^^^ 256 = (xor10 (base2048 u) 256).val := rfl
    have hrefl : refl10N 853 (xor10 (base2048 u) 256).val = (refl10 853 (xor10 (base2048 u) 256)).val :=
      refl10N_eq 853 (xor10 (base2048 u) 256)
    have hh : hLRN (refl10 853 (xor10 (base2048 u) 256)).val = hLR (refl10 853 (xor10 (base2048 u) 256)) := rfl
    rw [hx, hrefl, hh]
    cases layer2048 u <;> cases hLR (refl10 853 (xor10 (base2048 u) 256)) <;> rfl
  | 16 => exact swapW_val_eq_xor 15 u
  | 17 => exact swapW_val_eq_xor 255 u
  | _ + 18 => rfl

/-- `Fin 2048` counterpart of `applyRedWPrimN idx`. -/
def redWAut2048 (idx : Nat) : Fin 2048 → Fin 2048 :=
  match idx with
  | 0 => liftLinear (swapPair 0) 0
  | 1 => liftLinear (swapPair 1) 0
  | 2 => liftLinear (swapPair 2) 0
  | 3 => evalRedWPrim (.flip 0)
  | 4 => evalRedWPrim (.flip 1)
  | 5 => evalRedWPrim (.flip 2)
  | 6 => evalRedWPrim (.flip 3)
  | 7 => swapW 15
  | k + 8 =>
    if h : k < 1024 then
      let w : Fin 1024 := ⟨k, h⟩
      if isWRefl w then wRefl w else id
    else id

lemma isAutRedW_redWAut2048 (idx : Nat) : IsAutRedW (redWAut2048 idx) := by
  match idx with
  | 0 => exact isAutRedW_swap0
  | 1 => exact aut_base1.toRedW
  | 2 => exact aut_base2.toRedW
  | 3 => exact isAutRedW_evalRedWPrim (.flip 0)
  | 4 => exact isAutRedW_evalRedWPrim (.flip 1)
  | 5 => exact isAutRedW_evalRedWPrim (.flip 2)
  | 6 => exact isAutRedW_evalRedWPrim (.flip 3)
  | 7 => exact (isAut2048_swapW 15 (by decide)).toRedW
  | k + 8 =>
    dsimp only [redWAut2048]
    split_ifs with hk hw
    · exact isAutRedW_wRefl ⟨k, hk⟩ hw
    · exact IsAutRedW.id
    · exact IsAutRedW.id

lemma applyRedWPrimN_eq (idx : Nat) (u : Fin 2048) :
    applyRedWPrimN idx u.val = (redWAut2048 idx u).val := by
  match idx with
  | 0 =>
    unfold applyRedWPrimN redWAut2048 liftLinear
    simp only [Nat.zero_testBit, Bool.xor_false, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapPairN_eq 0 _
  | 1 =>
    unfold applyRedWPrimN redWAut2048 liftLinear
    simp only [Nat.zero_testBit, Bool.xor_false, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapPairN_eq 1 _
  | 2 =>
    unfold applyRedWPrimN redWAut2048 liftLinear
    simp only [Nat.zero_testBit, Bool.xor_false, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapPairN_eq 2 _
  | 3 =>
    unfold applyRedWPrimN redWAut2048 evalRedWPrim evalRedWPrim.mk2048_flip
    simp only [land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapTwoN_eq ⟨0, by omega⟩ ⟨1, by omega⟩ _
  | 4 =>
    unfold applyRedWPrimN redWAut2048 evalRedWPrim evalRedWPrim.mk2048_flip
    simp only [land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapTwoN_eq ⟨2, by omega⟩ ⟨3, by omega⟩ _
  | 5 =>
    unfold applyRedWPrimN redWAut2048 evalRedWPrim evalRedWPrim.mk2048_flip
    simp only [land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapTwoN_eq ⟨4, by omega⟩ ⟨5, by omega⟩ _
  | 6 =>
    unfold applyRedWPrimN redWAut2048 evalRedWPrim evalRedWPrim.mk2048_flip
    simp only [land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
    congr 1; exact swapTwoN_eq ⟨6, by omega⟩ ⟨7, by omega⟩ _
  | 7 => exact swapW_val_eq_xor 15 u
  | k + 8 =>
    unfold applyRedWPrimN redWAut2048
    by_cases hk : k < 1024
    · simp only [hk, decide_true, Bool.true_and, dite_true]
      by_cases hw : isWReflN k = true
      · have hw' : isWRefl ⟨k, hk⟩ = true := hw
        simp only [hw, hw', ↓reduceIte, wRefl, land1023_eq_base2048, land1024_eq_layer, mk2048_val_eq_or]
        congr 1; exact refl10N_eq ⟨k, hk⟩ (base2048 u)
      · have hw' : isWRefl ⟨k, hk⟩ ≠ true := hw
        simp [hw, hw']
    · simp [hk]

def applyWordFin (primFin : Nat → Fin 2048 → Fin 2048) (w : List Nat) (u : Fin 2048) : Fin 2048 :=
  w.foldr (fun idx acc => primFin idx acc) u

lemma applyWordN_eq (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (w : List Nat) (u : Fin 2048) :
    applyWordN prim w u.val = (applyWordFin primFin w u).val := by
  induction w with
  | nil => rfl
  | cons idx rest ih =>
    show bindNat (applyWordN prim rest u.val) (fun a => prim idx a) = (primFin idx (applyWordFin primFin rest u)).val
    rw [bindNat_eq, ih, hprim]

lemma flipBit_val_eq_xor1024 (u : Fin 2048) : (flipBit u).val = u.val ^^^ 1024 := by
  have h := swapW_val_eq_xor 0 u
  have hflip : swapW 0 u = flipBit u := by
    unfold swapW flipBit; rw [xor10_zero]
  rw [hflip] at h
  exact h.symm

/-- Soundness of raw-`Nat` `checkOrbitTreesN`: if every word `w ∈ words` preserves `f` and
    every `canFlip`-eligible `u` satisfies `f (flipBit u) = f u`, then summing `f` over the
    2048-bit mask `nbMask` equals `∑ (r, m, _) ∈ orbits, m • f r`. -/
theorem sum_mask2048_eq_of_checkOrbitTreesN {β : Type*} [AddCommMonoid β]
    (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (words : List (List Nat)) (canFlip : Nat → Bool) (nbMask : Nat)
    (orbits : List (Nat × Nat × List (Nat × Option Nat)))
    (f : Fin 2048 → β)
    (hwords : ∀ w ∈ words, ∀ u : Fin 2048, f (applyWordFin primFin w u) = f u)
    (hflip : ∀ u : Fin 2048, canFlip u.val = true → f (flipBit u) = f u)
    (hcheck : checkOrbitTreesN prim words canFlip nbMask orbits = true) :
    (∀ o ∈ orbits, o.1 < 2048) ∧
    ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true), f u =
      (orbits.map fun o => if h : o.1 < 2048 then o.2.1 • f ⟨o.1, h⟩ else 0).sum := by
  have hwalk_go : ∀ (r : Fin 2048) (es : List (Nat × Option Nat)) (reached cnt : Nat)
      (hlt : reached < 2 ^ 2048)
      (hinv : ∀ u : Fin 2048, reached.testBit u.val = true → f u = f r)
      (hcard : (Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true)).card = cnt)
      (reached' cnt' : Nat)
      (hres : walkOrbitN.go prim words canFlip nbMask es reached cnt = some (reached', cnt')),
      reached' < 2 ^ 2048 ∧
      (∀ u : Fin 2048, reached'.testBit u.val = true → f u = f r) ∧
      (Finset.univ.filter (fun u : Fin 2048 => reached'.testBit u.val = true)).card = cnt' := by
    intro r es
    induction es with
    | nil =>
      intro reached cnt hlt hinv hcard reached' cnt' hres
      unfold walkOrbitN.go at hres
      injection hres with hp; injection hp with hr hc; subst hr; subst hc
      exact ⟨hlt, hinv, hcard⟩
    | cons e rest ih =>
      intro reached cnt hlt hinv hcard reached' cnt' hres
      rcases e with ⟨par, oidx⟩
      unfold walkOrbitN.go at hres
      simp only [bindNat_eq, shr_and1_eq_zero_iff, shr_and1_eq_one_iff] at hres
      by_cases hpar : reached.testBit par = true
      · have hpar_lt : par < 2048 := by
          by_contra hge; push Not at hge
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge))
          rw [this] at hpar; exact Bool.false_ne_true hpar
        set parF : Fin 2048 := ⟨par, hpar_lt⟩
        simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        match oidx with
        | none =>
          simp only at hres
          by_cases hcf : canFlip par = true
          · simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
            have hch_eq : par ^^^ 1024 = (flipBit parF).val := (flipBit_val_eq_xor1024 parF).symm
            set chF : Fin 2048 := flipBit parF
            rw [hch_eq] at hres
            by_cases hbad : (!nbMask.testBit chF.val || reached.testBit chF.val) = true
            · simp [hbad] at hres
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
              have hnew : reached.testBit chF.val = false := by
                cases hc : reached.testBit chF.val; rfl; simp [hc] at hbad
              have hlt' : (reached ||| (1 <<< chF.val)) < 2 ^ 2048 :=
                Nat.or_lt_two_pow hlt (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) chF.isLt)
              have hinv' : ∀ u : Fin 2048, (reached ||| (1 <<< chF.val)).testBit u.val = true → f u = f r := by
                intro u hu; rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
                rcases hu with h1 | h2
                · exact hinv u h1
                · have : u = chF := Fin.ext h2; rw [this, hflip parF hcf, hinv parF hpar]
              obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_2048 reached chF hnew
              have hcard' : (Finset.univ.filter (fun u : Fin 2048 => (reached ||| (1 <<< chF.val)).testBit u.val = true)).card = cnt + 1 := by
                rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
              exact ih _ _ hlt' hinv' hcard' reached' cnt' hres
          · simp [hcf] at hres
        | some gi =>
          simp only at hres
          cases hget : words[gi]? with
          | none => simp [hget] at hres
          | some w =>
            simp only [hget] at hres
            have hw_mem : w ∈ words := List.mem_of_getElem? hget
            have hch_eq : applyWordN prim w par = (applyWordFin primFin w parF).val :=
              applyWordN_eq prim primFin hprim w parF
            set chF : Fin 2048 := applyWordFin primFin w parF
            rw [hch_eq] at hres
            by_cases hbad : (!nbMask.testBit chF.val || reached.testBit chF.val) = true
            · simp [hbad] at hres
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
              have hnew : reached.testBit chF.val = false := by
                cases hc : reached.testBit chF.val; rfl; simp [hc] at hbad
              have hlt' : (reached ||| (1 <<< chF.val)) < 2 ^ 2048 :=
                Nat.or_lt_two_pow hlt (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) chF.isLt)
              have hinv' : ∀ u : Fin 2048, (reached ||| (1 <<< chF.val)).testBit u.val = true → f u = f r := by
                intro u hu; rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
                rcases hu with h1 | h2
                · exact hinv u h1
                · have : u = chF := Fin.ext h2; rw [this, hwords w hw_mem parF, hinv parF hpar]
              obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_2048 reached chF hnew
              have hcard' : (Finset.univ.filter (fun u : Fin 2048 => (reached ||| (1 <<< chF.val)).testBit u.val = true)).card = cnt + 1 := by
                rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
              exact ih _ _ hlt' hinv' hcard' reached' cnt' hres
      · simp [hpar] at hres
  have hgo : ∀ (os : List (Nat × Nat × List (Nat × Option Nat))) (allReached : Nat),
      checkOrbitTreesN.go prim words canFlip nbMask os allReached = true →
      (∀ o ∈ os, o.1 < 2048) ∧
      ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => nbMask.testBit u.val = true), f u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true), f u) +
        (os.map fun o => if h : o.1 < 2048 then o.2.1 • f ⟨o.1, h⟩ else 0).sum := by
    intro os
    induction os with
    | nil =>
      intro allReached h
      unfold checkOrbitTreesN.go at h
      have heq : allReached = nbMask := beq_iff_eq.mp h
      subst heq; exact ⟨by simp, by simp⟩
    | cons o rest ih =>
      rcases o with ⟨r, m, edges⟩
      intro allReached h
      unfold checkOrbitTreesN.go at h
      simp only [bindNat_eq] at h
      cases hwalk : walkOrbitN prim words canFlip nbMask r edges with
      | none => simp [hwalk] at h
      | some rc =>
        rcases rc with ⟨reached, cnt⟩
        simp only [hwalk] at h
        by_cases hbad : (cnt != m || (allReached &&& reached) != 0) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hcnt : cnt = m := by
            cases h1 : (cnt == m); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          have hdisj : allReached &&& reached = 0 := by
            cases h1 : ((allReached &&& reached) == 0); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          unfold walkOrbitN at hwalk
          simp only [shr_and1_eq_one_iff] at hwalk
          by_cases hr_ok : (r < 2048 && nbMask.testBit r) = true
          · simp only [hr_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwalk
            have hr_lt : r < 2048 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hr_ok).1
            set rF : Fin 2048 := ⟨r, hr_lt⟩
            have hbase_lt : (1 <<< r) < 2 ^ 2048 := by
              rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hr_lt
            have hbase_inv : ∀ u : Fin 2048, (1 <<< r).testBit u.val = true → f u = f rF := by
              intro u hu; rw [testBit_one_shl, decide_eq_true_eq] at hu; exact congrArg f (Fin.ext hu)
            have hbase_card : (Finset.univ.filter (fun u : Fin 2048 => (1 <<< r).testBit u.val = true)).card = 1 := by
              have hset : Finset.univ.filter (fun u : Fin 2048 => (1 <<< r).testBit u.val = true) = {rF} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  testBit_one_shl, decide_eq_true_eq, Fin.ext_iff]; rfl
              rw [hset, Finset.card_singleton]
            obtain ⟨_, hinv, hcard⟩ := hwalk_go rF edges (1 <<< r) 1 hbase_lt hbase_inv hbase_card reached cnt hwalk
            have hsum_orb : ∑ u ∈ Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true), f u =
                m • f rF := by
              rw [Finset.sum_congr rfl (fun u hu => hinv u (Finset.mem_filter.mp hu).2),
                  Finset.sum_const, hcard, hcnt]
            have hunion : Finset.univ.filter (fun u : Fin 2048 => (allReached ||| reached).testBit u.val = true) =
                Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true) ∪
                Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true) := by
              ext u; simp [Nat.testBit_or]
            have hdisj_set : Disjoint
                (Finset.univ.filter (fun u : Fin 2048 => allReached.testBit u.val = true))
                (Finset.univ.filter (fun u : Fin 2048 => reached.testBit u.val = true)) := by
              rw [Finset.disjoint_filter]
              intro u _ h1 h2
              have htb := congrArg (fun n => n.testBit u.val) hdisj
              rw [Nat.testBit_and, Nat.zero_testBit, h1, h2] at htb
              exact Bool.false_ne_true htb.symm
            obtain ⟨hrest_lt, hrest_sum⟩ := ih (allReached ||| reached) h
            refine ⟨fun o ho => by rcases List.mem_cons.mp ho with rfl | hmem; exact hr_lt; exact hrest_lt o hmem, ?_⟩
            rw [hrest_sum, hunion, Finset.sum_union hdisj_set, hsum_orb,
                List.map_cons, List.sum_cons, dif_pos hr_lt, add_assoc]
          · simp [hr_ok] at hwalk
  obtain ⟨hlt, h0⟩ := hgo orbits 0 hcheck
  have hemp : Finset.univ.filter (fun u : Fin 2048 => (0 : Nat).testBit u.val = true) = ∅ := by
    ext u; simp
  rw [hemp, Finset.sum_empty, zero_add] at h0
  exact ⟨hlt, h0⟩

/-- Soundness of raw-`Nat` `checkOrbitTrees1024N` for `O^-(10,2)` reflections. -/
theorem sum_mask1024_eq_of_checkOrbitTrees1024N {β : Type*} [AddCommMonoid β]
    (reflWs : List Nat) (nbMask : Nat)
    (orbits : List (Nat × Nat × List (Nat × Nat)))
    (f : Fin 1024 → β)
    (hws : ∀ w ∈ reflWs, ∃ (hw : w < 1024), ∀ u : Fin 1024, f (refl10 ⟨w, hw⟩ u) = f u)
    (hcheck : checkOrbitTrees1024N reflWs nbMask orbits = true) :
    (∀ o ∈ orbits, o.1 < 1024) ∧
    ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => nbMask.testBit u.val = true), f u =
      (orbits.map fun o => if h : o.1 < 1024 then o.2.1 • f ⟨o.1, h⟩ else 0).sum := by
  have hwalk_go : ∀ (r : Fin 1024) (es : List (Nat × Nat)) (reached cnt : Nat)
      (hlt : reached < 2 ^ 1024)
      (hinv : ∀ u : Fin 1024, reached.testBit u.val = true → f u = f r)
      (hcard : (Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true)).card = cnt)
      (reached' cnt' : Nat)
      (hres : walkOrbit1024N.go reflWs nbMask es reached cnt = some (reached', cnt')),
      reached' < 2 ^ 1024 ∧
      (∀ u : Fin 1024, reached'.testBit u.val = true → f u = f r) ∧
      (Finset.univ.filter (fun u : Fin 1024 => reached'.testBit u.val = true)).card = cnt' := by
    intro r es
    induction es with
    | nil =>
      intro reached cnt hlt hinv hcard reached' cnt' hres
      unfold walkOrbit1024N.go at hres
      injection hres with hp; injection hp with hr hc; subst hr; subst hc
      exact ⟨hlt, hinv, hcard⟩
    | cons e rest ih =>
      intro reached cnt hlt hinv hcard reached' cnt' hres
      rcases e with ⟨par, gi⟩
      unfold walkOrbit1024N.go at hres
      simp only [bindNat_eq, shr_and1_eq_zero_iff, shr_and1_eq_one_iff] at hres
      by_cases hpar : reached.testBit par = true
      · have hpar_lt : par < 1024 := by
          by_contra hge; push Not at hge
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hge))
          rw [this] at hpar; exact Bool.false_ne_true hpar
        set parF : Fin 1024 := ⟨par, hpar_lt⟩
        simp only [hpar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        cases hget : reflWs[gi]? with
        | none => simp [hget] at hres
        | some w =>
          simp only [hget] at hres
          obtain ⟨hw_lt, hw_inv⟩ := hws w (List.mem_of_getElem? hget)
          have hch_eq : refl10N w par = (refl10 ⟨w, hw_lt⟩ parF).val := refl10N_eq ⟨w, hw_lt⟩ parF
          set chF : Fin 1024 := refl10 ⟨w, hw_lt⟩ parF
          rw [hch_eq] at hres
          by_cases hbad : (!nbMask.testBit chF.val || reached.testBit chF.val) = true
          · simp [hbad] at hres
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
            have hnew : reached.testBit chF.val = false := by
              cases hc : reached.testBit chF.val; rfl; simp [hc] at hbad
            have hlt' : (reached ||| (1 <<< chF.val)) < 2 ^ 1024 :=
              Nat.or_lt_two_pow hlt (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) chF.isLt)
            have hinv' : ∀ u : Fin 1024, (reached ||| (1 <<< chF.val)).testBit u.val = true → f u = f r := by
              intro u hu; rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hu
              rcases hu with h1 | h2
              · exact hinv u h1
              · have : u = chF := Fin.ext h2; rw [this, hw_inv parF, hinv parF hpar]
            obtain ⟨hset, hnotmem⟩ := filter_or_one_shl_1024 reached chF hnew
            have hcard' : (Finset.univ.filter (fun u : Fin 1024 => (reached ||| (1 <<< chF.val)).testBit u.val = true)).card = cnt + 1 := by
              rw [hset, Finset.card_insert_of_notMem hnotmem, hcard]
            exact ih _ _ hlt' hinv' hcard' reached' cnt' hres
      · simp [hpar] at hres
  have hgo : ∀ (os : List (Nat × Nat × List (Nat × Nat))) (allReached : Nat),
      checkOrbitTrees1024N.go reflWs nbMask os allReached = true →
      (∀ o ∈ os, o.1 < 1024) ∧
      ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => nbMask.testBit u.val = true), f u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true), f u) +
        (os.map fun o => if h : o.1 < 1024 then o.2.1 • f ⟨o.1, h⟩ else 0).sum := by
    intro os
    induction os with
    | nil =>
      intro allReached h
      unfold checkOrbitTrees1024N.go at h
      have heq : allReached = nbMask := beq_iff_eq.mp h
      subst heq; exact ⟨by simp, by simp⟩
    | cons o rest ih =>
      rcases o with ⟨r, m, edges⟩
      intro allReached h
      unfold checkOrbitTrees1024N.go at h
      simp only [bindNat_eq] at h
      cases hwalk : walkOrbit1024N reflWs nbMask r edges with
      | none => simp [hwalk] at h
      | some rc =>
        rcases rc with ⟨reached, cnt⟩
        simp only [hwalk] at h
        by_cases hbad : (cnt != m || (allReached &&& reached) != 0) = true
        · simp [hbad] at h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          have hcnt : cnt = m := by
            cases h1 : (cnt == m); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          have hdisj : allReached &&& reached = 0 := by
            cases h1 : ((allReached &&& reached) == 0); simp [bne, h1] at hbad; exact beq_iff_eq.mp h1
          unfold walkOrbit1024N at hwalk
          simp only [shr_and1_eq_one_iff] at hwalk
          by_cases hr_ok : (r < 1024 && nbMask.testBit r) = true
          · simp only [hr_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwalk
            have hr_lt : r < 1024 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hr_ok).1
            set rF : Fin 1024 := ⟨r, hr_lt⟩
            have hbase_lt : (1 <<< r) < 2 ^ 1024 := by
              rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hr_lt
            have hbase_inv : ∀ u : Fin 1024, (1 <<< r).testBit u.val = true → f u = f rF := by
              intro u hu; rw [testBit_one_shl, decide_eq_true_eq] at hu; exact congrArg f (Fin.ext hu)
            have hbase_card : (Finset.univ.filter (fun u : Fin 1024 => (1 <<< r).testBit u.val = true)).card = 1 := by
              have hset : Finset.univ.filter (fun u : Fin 1024 => (1 <<< r).testBit u.val = true) = {rF} := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  testBit_one_shl, decide_eq_true_eq, Fin.ext_iff]; rfl
              rw [hset, Finset.card_singleton]
            obtain ⟨_, hinv, hcard⟩ := hwalk_go rF edges (1 <<< r) 1 hbase_lt hbase_inv hbase_card reached cnt hwalk
            have hsum_orb : ∑ u ∈ Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true), f u =
                m • f rF := by
              rw [Finset.sum_congr rfl (fun u hu => hinv u (Finset.mem_filter.mp hu).2),
                  Finset.sum_const, hcard, hcnt]
            have hunion : Finset.univ.filter (fun u : Fin 1024 => (allReached ||| reached).testBit u.val = true) =
                Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true) ∪
                Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true) := by
              ext u; simp [Nat.testBit_or]
            have hdisj_set : Disjoint
                (Finset.univ.filter (fun u : Fin 1024 => allReached.testBit u.val = true))
                (Finset.univ.filter (fun u : Fin 1024 => reached.testBit u.val = true)) := by
              rw [Finset.disjoint_filter]
              intro u _ h1 h2
              have htb := congrArg (fun n => n.testBit u.val) hdisj
              rw [Nat.testBit_and, Nat.zero_testBit, h1, h2] at htb
              exact Bool.false_ne_true htb.symm
            obtain ⟨hrest_lt, hrest_sum⟩ := ih (allReached ||| reached) h
            refine ⟨fun o ho => by rcases List.mem_cons.mp ho with rfl | hmem; exact hr_lt; exact hrest_lt o hmem, ?_⟩
            rw [hrest_sum, hunion, Finset.sum_union hdisj_set, hsum_orb,
                List.map_cons, List.sum_cons, dif_pos hr_lt, add_assoc]
          · simp [hr_ok] at hwalk
  obtain ⟨hlt, h0⟩ := hgo orbits 0 hcheck
  have hemp : Finset.univ.filter (fun u : Fin 1024 => (0 : Nat).testBit u.val = true) = ∅ := by
    ext u; simp
  rw [hemp, Finset.sum_empty, zero_add] at h0
  exact ⟨hlt, h0⟩

end RamseyK7
