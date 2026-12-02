import RamseyK7.BitMask2048
import RamseyK7.Defs

/-!
# Geometry of `VO^-(10,2) + F + W` and the 2048-Block Unified Boundary Graphon `W2048_bd`

Defines:
- `xor10`, `Q10`, `B10`, `inF`, `inW`, `inW0`, `part10`, `featA/B/C`, `betaK3`, `cidOf` on `Fin 1024`,
- exact algebraic proofs of `F ⊕ W = F`, `W ⊆ ker(A, B, C)`, `ker(cidOf) = W0`,
- 2048-vertex encoding `Fin 2048 ≃ Bool × Fin 1024`, `edgeTypeRed`, `edgeTypeBlue`, `edgeTypeRedNoF`,
- the 2-parameter boundary graphon `W2048_bd (q r : ℝ)` with entries in `{0, q, r, 1}`,
- O(1) native GMP 2048-bit adjacency masks `rm1, rm2, rm3, rm13, rmA, bm1, bm2, bm3, bm13, bmA`
  and their exact `testBit` characterizations.
-/

namespace RamseyK7

set_option exponentiation.threshold 4096

open Finset BigOperators

/-! ### Part 1: Base `F_2^{10}` Geometry (`VO^-(10,2) + F + W`) -/

lemma xor10_comm (x y : Fin 1024) : xor10 x y = xor10 y x := by
  ext; exact Nat.xor_comm x.val y.val

lemma xor10_assoc (x y z : Fin 1024) : xor10 (xor10 x y) z = xor10 x (xor10 y z) := by
  ext; exact Nat.xor_assoc x.val y.val z.val

lemma xor10_self (x : Fin 1024) : xor10 x x = 0 := by
  ext; exact Nat.xor_self x.val

lemma xor10_zero (x : Fin 1024) : xor10 x 0 = x := by
  ext; exact Nat.xor_zero x.val

lemma zero_xor10 (x : Fin 1024) : xor10 0 x = x := by
  ext; exact Nat.zero_xor x.val

lemma xor10_cancel_left (x y : Fin 1024) : xor10 x (xor10 x y) = y := by
  rw [← xor10_assoc, xor10_self, zero_xor10]

lemma bit10_xor10 (x y : Fin 1024) (i : Nat) :
    bit10 (xor10 x y) i = xor (bit10 x i) (bit10 y i) := by
  unfold bit10 xor10; simp [Nat.testBit_xor]

private lemma bool_pair_and (a1 a2 b1 b2 : Bool) :
    (xor a1 b1 && xor a2 b2) =
      xor (a1 && a2) (xor (b1 && b2) ((a1 && b2) != (a2 && b1))) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma bool_pair_or (a1 a2 b1 b2 : Bool) :
    (xor a1 b1 || xor a2 b2) =
      xor (a1 || a2) (xor (b1 || b2) ((a1 && b2) != (a2 && b1))) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma bool_pair_lin (a1 a2 b1 b2 c1 c2 : Bool) :
    ((xor a1 b1 && c2) != (xor a2 b2 && c1)) =
      xor ((a1 && c2) != (a2 && c1)) ((b1 && c2) != (b2 && c1)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

lemma Q10_zero : Q10 0 = false := by decide

lemma B10_symm (x y : Fin 1024) : B10 x y = B10 y x := by
  unfold B10 B10N
  have h : ∀ a b c d : Bool, ((a && d) != (b && c)) = ((c && b) != (d && a)) := by decide
  rw [h (x.val.testBit 0) (x.val.testBit 1) (y.val.testBit 0) (y.val.testBit 1),
      h (x.val.testBit 2) (x.val.testBit 3) (y.val.testBit 2) (y.val.testBit 3),
      h (x.val.testBit 4) (x.val.testBit 5) (y.val.testBit 4) (y.val.testBit 5),
      h (x.val.testBit 6) (x.val.testBit 7) (y.val.testBit 6) (y.val.testBit 7),
      h (x.val.testBit 8) (x.val.testBit 9) (y.val.testBit 8) (y.val.testBit 9)]

lemma B10_self (x : Fin 1024) : B10 x x = false := by
  unfold B10 B10N
  have h : ∀ a b : Bool, ((a && b) != (b && a)) = false := by decide
  simp [h]

lemma B10_zero_left (y : Fin 1024) : B10 0 y = false := by
  unfold B10 B10N; simp

lemma B10_xor_left (x y z : Fin 1024) : B10 (xor10 x y) z = xor (B10 x z) (B10 y z) := by
  unfold B10 B10N
  simp only [xor10, Nat.testBit_xor, bool_pair_lin]
  have h : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Bool,
      xor (xor a1 b1) (xor (xor a2 b2) (xor (xor a3 b3) (xor (xor a4 b4) (xor a5 b5)))) =
      xor (xor a1 (xor a2 (xor a3 (xor a4 a5)))) (xor b1 (xor b2 (xor b3 (xor b4 b5)))) := by
    intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  exact h _ _ _ _ _ _ _ _ _ _

lemma Q10_xor (x y : Fin 1024) : Q10 (xor10 x y) = xor (xor (Q10 x) (Q10 y)) (B10 x y) := by
  unfold Q10 Q10N B10 B10N
  simp only [xor10, Nat.testBit_xor, bool_pair_and, bool_pair_or]
  generalize (x.val.testBit 0 && x.val.testBit 1) = a1; generalize (y.val.testBit 0 && y.val.testBit 1) = b1
  generalize ((x.val.testBit 0 && y.val.testBit 1) != (x.val.testBit 1 && y.val.testBit 0)) = c1
  generalize (x.val.testBit 2 && x.val.testBit 3) = a2; generalize (y.val.testBit 2 && y.val.testBit 3) = b2
  generalize ((x.val.testBit 2 && y.val.testBit 3) != (x.val.testBit 3 && y.val.testBit 2)) = c2
  generalize (x.val.testBit 4 && x.val.testBit 5) = a3; generalize (y.val.testBit 4 && y.val.testBit 5) = b3
  generalize ((x.val.testBit 4 && y.val.testBit 5) != (x.val.testBit 5 && y.val.testBit 4)) = c3
  generalize (x.val.testBit 6 && x.val.testBit 7) = a4; generalize (y.val.testBit 6 && y.val.testBit 7) = b4
  generalize ((x.val.testBit 6 && y.val.testBit 7) != (x.val.testBit 7 && y.val.testBit 6)) = c4
  generalize (x.val.testBit 8 || x.val.testBit 9) = a5; generalize (y.val.testBit 8 || y.val.testBit 9) = b5
  generalize ((x.val.testBit 8 && y.val.testBit 9) != (x.val.testBit 9 && y.val.testBit 8)) = c5
  have h1 : ∀ u1 v1 w1 u2 v2 w2 : Bool,
      xor (xor u1 (xor v1 w1)) (xor u2 (xor v2 w2)) =
      xor (xor u1 u2) (xor (xor v1 v2) (xor w1 w2)) := by decide
  rw [h1 a4 b4 c4 a5 b5 c5, h1 a3 b3 c3, h1 a2 b2 c2, h1 a1 b1 c1]
  have h2 : ∀ u v w : Bool, xor u (xor v w) = xor (xor u v) w := by decide
  exact h2 _ _ _

lemma inF_zero : inF 0 = false := by decide
lemma inW_zero : inW 0 = false := by decide
lemma inW0_zero : inW0 0 = true := by decide

lemma FList_nodup : FList.Nodup := by decide
lemma FList_length : FList.length = 32 := by decide
lemma WList_nodup : WList.Nodup := by decide
lemma WList_length : WList.length = 7 := by decide

lemma mem_FList_iff (z : Fin 1024) : z ∈ FList ↔ inF z = true := by
  have h := forall_fin1024 (fun i => decide (i ∈ FList) == inF i) (by decide) z
  have heq : decide (z ∈ FList) = inF z := beq_iff_eq.mp h
  rw [← heq, decide_eq_true_eq]

lemma mem_WList_iff (z : Fin 1024) : z ∈ WList ↔ inW z = true := by
  have h := forall_fin1024 (fun i => decide (i ∈ WList) == inW i) (by decide) z
  have heq : decide (z ∈ WList) = inW z := beq_iff_eq.mp h
  rw [← heq, decide_eq_true_eq]

lemma mem_W0List_iff (z : Fin 1024) : z ∈ W0List ↔ inW0 z = true := by
  have h := forall_fin1024 (fun i => decide (i ∈ W0List) == inW0 i) (by decide) z
  have heq : decide (z ∈ W0List) = inW0 z := beq_iff_eq.mp h
  rw [← heq, decide_eq_true_eq]

lemma inF_imp_Q10 (z : Fin 1024) (h : inF z = true) : Q10 z = true := by
  have h1 := forall_fin1024 (fun i => !inF i || Q10 i) (by decide) z
  simp [h] at h1; exact h1

lemma inW_imp_not_Q10 (z : Fin 1024) (h : inW z = true) : Q10 z = false := by
  have h1 := forall_fin1024 (fun i => !inW i || !Q10 i) (by decide) z
  simp [h] at h1; exact h1

lemma inW_imp_not_inF (z : Fin 1024) (h : inW z = true) : inF z = false := by
  by_contra hF
  have hFt : inF z = true := by cases hf : inF z <;> simp_all
  have h1 := inF_imp_Q10 z hFt
  have h2 := inW_imp_not_Q10 z h
  rw [h1] at h2; exact Bool.false_ne_true h2.symm

lemma part10_xor (x y : Fin 1024) : part10 (xor10 x y) = xor (part10 x) (part10 y) := by
  unfold part10 part10N; simp only [xor10, Nat.testBit_xor]
  generalize x.val.testBit 0 = a0; generalize x.val.testBit 1 = a1; generalize x.val.testBit 8 = a8
  generalize y.val.testBit 0 = b0; generalize y.val.testBit 1 = b1; generalize y.val.testBit 8 = b8
  cases a0 <;> cases a1 <;> cases a8 <;> cases b0 <;> cases b1 <;> cases b8 <;> rfl

lemma inF_imp_part10 (z : Fin 1024) (h : inF z = true) : part10 z = true := by
  have h1 := forall_fin1024 (fun i => !inF i || part10 i) (by decide) z
  simp [h] at h1; exact h1

lemma inF_imp_part10_ne (x y : Fin 1024) (h : inF (xor10 x y) = true) : part10 x ≠ part10 y := by
  have hp := inF_imp_part10 (xor10 x y) h
  rw [part10_xor] at hp
  intro heq; rw [heq, Bool.xor_self] at hp; exact Bool.false_ne_true hp

lemma inW0_imp_not_part10 (z : Fin 1024) (h : inW0 z = true) : part10 z = false := by
  have h1 := forall_fin1024 (fun i => !inW0 i || !part10 i) (by decide) z
  simp [h] at h1; exact h1

private lemma testBit_cons (b : Bool) (m : Nat) :
    ((if b then 1 else 0) + 2 * m).testBit 0 = b ∧
    ∀ n, ((if b then 1 else 0) + 2 * m).testBit (n + 1) = m.testBit n := by
  constructor
  · rw [Nat.testBit_zero]; cases b <;> simp [Nat.add_mod, Nat.mul_mod_right]
  · intro n; rw [Nat.testBit_succ]
    cases b
    · simp
    · have hdiv : (1 + 2 * m) / 2 = m := by omega
      rw [if_pos rfl, hdiv]

private lemma testBit_pack7 (b0 b1 b2 b3 b4 b5 b6 : Bool) (k : Nat) :
    (pack7 b0 b1 b2 b3 b4 b5 b6).testBit k =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => false := by
  unfold pack7
  cases k with
  | zero => exact (testBit_cons _ _).1
  | succ k1 =>
    rw [(testBit_cons _ _).2]; cases k1 with
    | zero => exact (testBit_cons _ _).1
    | succ k2 =>
      rw [(testBit_cons _ _).2]; cases k2 with
      | zero => exact (testBit_cons _ _).1
      | succ k3 =>
        rw [(testBit_cons _ _).2]; cases k3 with
        | zero => exact (testBit_cons _ _).1
        | succ k4 =>
          rw [(testBit_cons _ _).2]; cases k4 with
          | zero => exact (testBit_cons _ _).1
          | succ k5 =>
            rw [(testBit_cons _ _).2]; cases k5 with
            | zero => exact (testBit_cons _ _).1
            | succ k6 =>
              rw [(testBit_cons _ _).2]; cases k6 with
              | zero => cases b6 <;> rfl
              | succ k7 =>
                have hlt : (if b6 then 1 else 0) < 2 ^ (k7 + 1) :=
                  lt_of_lt_of_le (show (if b6 then 1 else 0) < 2 ^ 1 by cases b6 <;> decide)
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
                exact Nat.testBit_lt_two_pow hlt

lemma cidOf_xor_val (x y : Fin 1024) : (cidOf (xor10 x y)).val = (cidOf x).val ^^^ (cidOf y).val := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold cidOf cidOfN
  dsimp only
  rw [Nat.testBit_xor, testBit_pack7, testBit_pack7, testBit_pack7]
  simp only [xor10, Nat.testBit_xor]
  have hx2 : ∀ a0 a1 b0 b1 : Bool, xor (xor a0 b0) (xor a1 b1) = xor (xor a0 a1) (xor b0 b1) := by decide
  have hx4 : ∀ a0 a2 a4 a6 b0 b2 b4 b6 : Bool,
      xor (xor a0 b0) (xor (xor a2 b2) (xor (xor a4 b4) (xor a6 b6))) =
      xor (xor a0 (xor a2 (xor a4 a6))) (xor b0 (xor b2 (xor b4 b6))) := by decide
  match k with
  | 0 => exact hx2 _ _ _ _
  | 1 => exact hx2 _ _ _ _
  | 2 => exact hx2 _ _ _ _
  | 3 => exact hx2 _ _ _ _
  | 4 => exact hx4 _ _ _ _ _ _ _ _
  | 5 => rfl
  | 6 => rfl
  | _ + 7 => rfl

lemma cidOf_eq_zero_iff (z : Fin 1024) : cidOf z = 0 ↔ inW0 z = true := by
  have h := forall_fin1024 (fun i => (cidOf i == 0) == inW0 i) (by decide) z
  have heq : (cidOf z == 0) = inW0 z := beq_iff_eq.mp h
  rw [← heq, beq_iff_eq]

private lemma nat_xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hk
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

lemma cidOf_eq_iff (x y : Fin 1024) : cidOf x = cidOf y ↔ inW0 (xor10 x y) = true := by
  rw [← cidOf_eq_zero_iff, Fin.ext_iff, Fin.ext_iff, cidOf_xor_val]
  exact (nat_xor_eq_zero_iff _ _).symm

lemma inW0_xor (x y : Fin 1024) (hx : inW0 x = true) (hy : inW0 y = true) :
    inW0 (xor10 x y) = true := by
  rw [← cidOf_eq_zero_iff] at hx hy ⊢
  ext; rw [cidOf_xor_val, hx, hy]; rfl

lemma inF_xor_inW0 (f w : Fin 1024) (hf : inF f = true) (hw : inW0 w = true) :
    inF (xor10 f w) = true := by
  have h1 : f ∈ FList := (mem_FList_iff f).mpr hf
  have h2 : w ∈ W0List := (mem_W0List_iff w).mpr hw
  have hall : FList.all (fun a => W0List.all (fun b => inF (xor10 a b))) = true := by decide
  rw [List.all_eq_true] at hall
  have hrow := hall f h1
  rw [List.all_eq_true] at hrow
  exact hrow w h2

lemma featA_xor (x y : Fin 1024) : featA (xor10 x y) = xor (featA x) (featA y) := by
  unfold featA featAN; simp only [xor10, Nat.testBit_xor]
  have h : ∀ a1 a3 a5 a7 b1 b3 b5 b7 : Bool,
      xor (xor a1 b1) (xor (xor a3 b3) (xor (xor a5 b5) (xor a7 b7))) =
      xor (xor a1 (xor a3 (xor a5 a7))) (xor b1 (xor b3 (xor b5 b7))) := by decide
  exact h _ _ _ _ _ _ _ _

lemma featB_xor (x y : Fin 1024) : featB (xor10 x y) = xor (featB x) (featB y) :=
  bit10_xor10 x y 8

lemma featC_xor (x y : Fin 1024) : featC (xor10 x y) = xor (featC x) (featC y) :=
  bit10_xor10 x y 9

lemma inW0_imp_featABC_false (w : Fin 1024) (hw : inW0 w = true) :
    featA w = false ∧ featB w = false ∧ featC w = false := by
  have h1 : w ∈ W0List := (mem_W0List_iff w).mpr hw
  have hall : W0List.all (fun z => !featA z && !featB z && !featC z) = true := by decide
  rw [List.all_eq_true] at hall
  have hz := hall w h1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
  exact ⟨hz.1.1, hz.1.2, hz.2⟩

lemma betaK3_xor_left (x y z : Fin 1024) :
    betaK3 (xor10 x y) z = xor (betaK3 x z) (betaK3 y z) := by
  change xor (featA (xor10 x y) && featA z)
    (xor (featA (xor10 x y) && featB z)
    (xor (featB (xor10 x y) && featB z)
    (xor (featB (xor10 x y) && featC z)
         (featC (xor10 x y) && featC z)))) = _
  rw [featA_xor, featB_xor, featC_xor]
  unfold betaK3 betaK3N
  change _ = xor
    (xor (featA x && featA z) (xor (featA x && featB z) (xor (featB x && featB z) (xor (featB x && featC z) (featC x && featC z)))))
    (xor (featA y && featA z) (xor (featA y && featB z) (xor (featB y && featB z) (xor (featB y && featC z) (featC y && featC z)))))
  generalize featA x = ax; generalize featB x = bx; generalize featC x = cx
  generalize featA y = ay; generalize featB y = by_; generalize featC y = cy
  generalize featA z = az; generalize featB z = bz; generalize featC z = cz
  cases ax <;> cases bx <;> cases cx <;> cases ay <;> cases by_ <;> cases cy <;>
  cases az <;> cases bz <;> cases cz <;> rfl

lemma betaK3_xor_right (x y z : Fin 1024) :
    betaK3 x (xor10 y z) = xor (betaK3 x y) (betaK3 x z) := by
  change xor (featA x && featA (xor10 y z))
    (xor (featA x && featB (xor10 y z))
    (xor (featB x && featB (xor10 y z))
    (xor (featB x && featC (xor10 y z))
         (featC x && featC (xor10 y z))))) = _
  rw [featA_xor, featB_xor, featC_xor]
  unfold betaK3 betaK3N
  change _ = xor
    (xor (featA x && featA y) (xor (featA x && featB y) (xor (featB x && featB y) (xor (featB x && featC y) (featC x && featC y)))))
    (xor (featA x && featA z) (xor (featA x && featB z) (xor (featB x && featB z) (xor (featB x && featC z) (featC x && featC z)))))
  generalize featA x = ax; generalize featB x = bx; generalize featC x = cx
  generalize featA y = ay; generalize featB y = by_; generalize featC y = cy
  generalize featA z = az; generalize featB z = bz; generalize featC z = cz
  cases ax <;> cases bx <;> cases cx <;> cases ay <;> cases by_ <;> cases cy <;>
  cases az <;> cases bz <;> cases cz <;> rfl

lemma betaK3_inW0_left (w y : Fin 1024) (hw : inW0 w = true) : betaK3 w y = false := by
  obtain ⟨hA, hB, hC⟩ := inW0_imp_featABC_false w hw
  change xor (featA w && featA y) (xor (featA w && featB y) (xor (featB w && featB y) (xor (featB w && featC y) (featC w && featC y)))) = false
  simp [hA, hB, hC]

lemma betaK3_inW0_right (x w : Fin 1024) (hw : inW0 w = true) : betaK3 x w = false := by
  obtain ⟨hA, hB, hC⟩ := inW0_imp_featABC_false w hw
  change xor (featA x && featA w) (xor (featA x && featB w) (xor (featB x && featB w) (xor (featB x && featC w) (featC x && featC w)))) = false
  simp [hA, hB, hC]

lemma betaK3_xor_inW0_left (x w y : Fin 1024) (hw : inW0 w = true) :
    betaK3 (xor10 x w) y = betaK3 x y := by
  rw [betaK3_xor_left, betaK3_inW0_left w y hw, Bool.xor_false]

lemma betaK3_xor_inW0_right (x y w : Fin 1024) (hw : inW0 w = true) :
    betaK3 x (xor10 y w) = betaK3 x y := by
  rw [betaK3_xor_right, betaK3_inW0_right x w hw, Bool.xor_false]

/-! ### Part 2: The 2048-Vertex Unified Boundary Graphon `W2048_bd (q r : ℝ)` -/

lemma layer2048_mk2048 (a : Bool) (x : Fin 1024) : layer2048 (mk2048 a x) = a := by
  unfold layer2048 mk2048; cases a <;> simp

lemma base2048_mk2048 (a : Bool) (x : Fin 1024) : base2048 (mk2048 a x) = x := by
  ext; unfold base2048 mk2048; cases a <;> simp [Nat.mod_eq_of_lt x.isLt]

lemma mk2048_layer_base (u : Fin 2048) : mk2048 (layer2048 u) (base2048 u) = u := by
  ext; unfold mk2048 layer2048 base2048
  by_cases h : 1024 ≤ u.val <;> simp [h] <;> omega

lemma orientBeta_symm_of_inF (x y : Fin 1024) (hF : inF (xor10 x y) = true) :
    orientBeta x y = orientBeta y x := by
  unfold orientBeta
  have hne := inF_imp_part10_ne x y hF
  cases hx : part10 x <;> cases hy : part10 y
  · exact False.elim (hne (hx.trans hy.symm))
  · rfl
  · rfl
  · exact False.elim (hne (hx.trans hy.symm))

lemma edgeTypeRed_symm (u v : Fin 2048) : edgeTypeRed u v = edgeTypeRed v u := by
  unfold edgeTypeRed
  dsimp only
  rw [xor10_comm (base2048 u) (base2048 v)]
  have hdiff : (layer2048 u != layer2048 v) = (layer2048 v != layer2048 u) := by
    cases layer2048 u <;> cases layer2048 v <;> rfl
  rw [hdiff]
  by_cases hF : inF (xor10 (base2048 v) (base2048 u)) = true
  · rw [if_pos hF, if_pos hF, orientBeta_symm_of_inF (base2048 v) (base2048 u) hF]
  · simp [hF]

lemma edgeTypeBlue_symm (u v : Fin 2048) : edgeTypeBlue u v = edgeTypeBlue v u := by
  unfold edgeTypeBlue; rw [edgeTypeRed_symm]

lemma edgeTypeRedNoF_symm (u v : Fin 2048) : edgeTypeRedNoF u v = edgeTypeRedNoF v u := by
  unfold edgeTypeRedNoF; rw [edgeTypeRed_symm]

lemma edgeTypeRed_lt4 (u v : Fin 2048) : edgeTypeRed u v < 4 := by
  unfold edgeTypeRed; dsimp only; split_ifs <;> omega

/-- The 2-parameter unified 2048-block boundary step graphon `W2048_bd q r` with entries in `{0, q, r, 1}`. -/
def W2048_bd (q r : ℝ) (u v : Fin 2048) : ℝ :=
  match edgeTypeRed u v with
  | 0 => 0
  | 1 => 1
  | 2 => q
  | _ => r

def W2048_blue (q r : ℝ) (u v : Fin 2048) : ℝ :=
  match edgeTypeBlue u v with
  | 0 => 0
  | 1 => 1
  | 2 => 1 - q
  | _ => 1 - r

lemma W2048_bd_symm (q r : ℝ) (u v : Fin 2048) : W2048_bd q r u v = W2048_bd q r v u := by
  unfold W2048_bd; rw [edgeTypeRed_symm]

lemma W2048_bd_unit {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (u v : Fin 2048) : 0 ≤ W2048_bd q r u v ∧ W2048_bd q r u v ≤ 1 := by
  unfold W2048_bd
  have hlt := edgeTypeRed_lt4 u v
  match edgeTypeRed u v with
  | 0 => exact ⟨le_refl 0, by norm_num⟩
  | 1 => exact ⟨by norm_num, le_refl 1⟩
  | 2 => exact ⟨hq0, hq1⟩
  | _ + 3 => exact ⟨hr0, hr1⟩

lemma one_sub_W2048_bd (q r : ℝ) (u v : Fin 2048) :
    1 - W2048_bd q r u v = W2048_blue q r u v := by
  unfold W2048_bd W2048_blue edgeTypeBlue
  cases h : edgeTypeRed u v with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => rfl

/-! ### Part 3: Reference Specs and Exact Bridges for O(1) Packed-GMP Masks (`KernelCore`) -/

def maskB0 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
def maskB1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def maskB2 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def maskB3 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def maskB4 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def maskB5 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
def maskB6 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
def maskB7 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
def maskB8 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def maskB9 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000

def maskFeatA : Nat := 0x33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc
def maskFeatB : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
def maskFeatC : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def maskBOf (x : Fin 1024) : Nat :=
  let m := if bit10 x 0 then maskB0 else 0
  let m := if bit10 x 1 then m ^^^ maskB1 else m
  let m := if bit10 x 2 then m ^^^ maskB2 else m
  let m := if bit10 x 3 then m ^^^ maskB3 else m
  let m := if bit10 x 4 then m ^^^ maskB4 else m
  let m := if bit10 x 5 then m ^^^ maskB5 else m
  let m := if bit10 x 6 then m ^^^ maskB6 else m
  let m := if bit10 x 7 then m ^^^ maskB7 else m
  let m := if bit10 x 8 then m ^^^ maskB8 else m
  if bit10 x 9 then m ^^^ maskB9 else m

def blueMaskSpec (x : Fin 1024) : Nat :=
  maskQ0 ^^^ maskBOf x ^^^ (if Q10 x then mask1024 else 0)

def fMaskSpec (x : Fin 1024) : Nat :=
  FList.foldl (fun acc f => acc ||| (1 <<< (x.val ^^^ f.val))) 0

def wMaskSpec (x : Fin 1024) : Nat :=
  WList.foldl (fun acc w => acc ||| (1 <<< (x.val ^^^ w.val))) 0

def betaMaskL (x : Fin 1024) : Nat :=
  let m := if featA x then maskFeatA ^^^ maskFeatB else 0
  let m := if featB x then m ^^^ maskFeatB ^^^ maskFeatC else m
  if featC x then m ^^^ maskFeatC else m

def betaMaskR (x : Fin 1024) : Nat :=
  let m := if featA x then maskFeatA else 0
  let m := if featB x then m ^^^ maskFeatA ^^^ maskFeatB else m
  if featC x then m ^^^ maskFeatB ^^^ maskFeatC else m

def orientBetaMaskSpec (x : Fin 1024) : Nat :=
  if !part10 x then betaMaskL x else betaMaskR x

/-- Pack two 1024-bit masks (`sameLayer`, `diffLayer`) into a 2048-bit mask for layer `a`. -/
@[inline] def pack2048 (a : Bool) (sameLayer diffLayer : Nat) : Nat :=
  if !a then sameLayer ||| (diffLayer <<< 1024)
  else diffLayer ||| (sameLayer <<< 1024)

lemma blueMask_eq_spec (x : Fin 1024) : blueMask x = blueMaskSpec x :=
  beq_iff_eq.mp (forall_fin1024 (fun i => blueMask i == blueMaskSpec i) (by decide) x)

lemma fMask_eq_spec (x : Fin 1024) : fMask x = fMaskSpec x :=
  beq_iff_eq.mp (forall_fin1024 (fun i => fMask i == fMaskSpec i) (by decide) x)

lemma wMask_eq_spec (x : Fin 1024) : wMask x = wMaskSpec x :=
  beq_iff_eq.mp (forall_fin1024 (fun i => wMask i == wMaskSpec i) (by decide) x)

lemma orientBetaMask_eq_spec (x : Fin 1024) : orientBetaMask x = orientBetaMaskSpec x :=
  beq_iff_eq.mp (forall_fin1024 (fun i => orientBetaMask i == orientBetaMaskSpec i) (by decide) x)

lemma pack2048Bit_eq_pack2048 (u : Fin 2048) (s d : Nat) :
    pack2048Bit (u.val >>> 10) s d = pack2048 (layer2048 u) s d := by
  unfold pack2048Bit pack2048 layer2048
  have hshr : u.val >>> 10 = u.val / 1024 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [hshr]
  by_cases h : 1024 ≤ u.val
  · have hdiv : u.val / 1024 = 1 := by omega
    rw [hdiv]; simp [h]
  · have hdiv : u.val / 1024 = 0 := by omega
    rw [hdiv]; simp [h]

lemma land1023_eq_base2048 (u : Fin 2048) : u.val &&& 1023 = (base2048 u).val := by
  simpa [base2048] using Nat.and_two_pow_sub_one_eq_mod u.val 10

lemma rm1_eq_pack (u : Fin 2048) :
    rm1 u = pack2048 (layer2048 u) (blueMask (base2048 u)) (blueMask (base2048 u) ^^^ wMask (base2048 u)) := by
  unfold rm1 rm1N; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma rm2_eq_pack (u : Fin 2048) :
    rm2 u = pack2048 (layer2048 u) (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u)))
              (fMask (base2048 u) &&& orientBetaMask (base2048 u)) := by
  unfold rm2 rm2N; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma rm3_eq_pack (u : Fin 2048) :
    rm3 u = pack2048 (layer2048 u) 0 (wMask (base2048 u)) := by
  unfold rm3 rm3N; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma rm13_eq_pack (u : Fin 2048) :
    rm13 u = blueMask (base2048 u) ||| (blueMask (base2048 u) <<< 1024) := by
  unfold rm13 rm13N; simp only [bindNat_eq, land1023_eq_base2048]; rfl

lemma rmA_eq_pack (u : Fin 2048) :
    rmA u = pack2048 (layer2048 u)
      (blueMask (base2048 u) ||| (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))))
      (blueMask (base2048 u) ||| (fMask (base2048 u) &&& orientBetaMask (base2048 u))) := by
  unfold rmA rmAN; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma bm1_eq_pack (u : Fin 2048) :
    bm1 u = pack2048 (layer2048 u)
      ((redAllMask (base2048 u) ^^^ fMask (base2048 u)) ||| (fMask (base2048 u) &&& orientBetaMask (base2048 u)))
      ((redAllMask (base2048 u) ^^^ fMask (base2048 u)) ||| (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u)))) := by
  unfold bm1 bm1N; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma bm13_eq_pack (u : Fin 2048) :
    bm13 u = pack2048 (layer2048 u)
      ((redAllMask (base2048 u) ^^^ fMask (base2048 u)) ||| (fMask (base2048 u) &&& orientBetaMask (base2048 u)))
      ((redAllMask (base2048 u) ^^^ fMask (base2048 u)) ||| (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))) ||| wMask (base2048 u)) := by
  unfold bm13 bm13N; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

lemma bmA_eq_pack (u : Fin 2048) :
    bmA u = pack2048 (layer2048 u) (redAllMask (base2048 u)) (redAllMask (base2048 u) ||| wMask (base2048 u)) := by
  unfold bmA bmAN; simp only [bindNat_eq, land1023_eq_base2048, pack2048Bit_eq_pack2048]; rfl

/-! ### Exact `testBit` and `< 2^1024` Proofs for All Masks -/

lemma maskQ0_lt : maskQ0 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB0_lt : maskB0 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB1_lt : maskB1 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB2_lt : maskB2 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB3_lt : maskB3 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB4_lt : maskB4 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB5_lt : maskB5 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB6_lt : maskB6 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB7_lt : maskB7 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB8_lt : maskB8 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB9_lt : maskB9 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskFeatA_lt : maskFeatA < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskFeatB_lt : maskFeatB < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskFeatC_lt : maskFeatC < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl

lemma testBit_maskQ0 : ∀ y : Fin 1024, maskQ0.testBit y.val = !Q10 y := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskQ0.testBit i.val == !Q10 i) (by decide) y)
lemma testBit_maskB0 : ∀ y : Fin 1024, maskB0.testBit y.val = bit10 y 1 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB0.testBit i.val == bit10 i 1) (by decide) y)
lemma testBit_maskB1 : ∀ y : Fin 1024, maskB1.testBit y.val = bit10 y 0 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB1.testBit i.val == bit10 i 0) (by decide) y)
lemma testBit_maskB2 : ∀ y : Fin 1024, maskB2.testBit y.val = bit10 y 3 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB2.testBit i.val == bit10 i 3) (by decide) y)
lemma testBit_maskB3 : ∀ y : Fin 1024, maskB3.testBit y.val = bit10 y 2 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB3.testBit i.val == bit10 i 2) (by decide) y)
lemma testBit_maskB4 : ∀ y : Fin 1024, maskB4.testBit y.val = bit10 y 5 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB4.testBit i.val == bit10 i 5) (by decide) y)
lemma testBit_maskB5 : ∀ y : Fin 1024, maskB5.testBit y.val = bit10 y 4 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB5.testBit i.val == bit10 i 4) (by decide) y)
lemma testBit_maskB6 : ∀ y : Fin 1024, maskB6.testBit y.val = bit10 y 7 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB6.testBit i.val == bit10 i 7) (by decide) y)
lemma testBit_maskB7 : ∀ y : Fin 1024, maskB7.testBit y.val = bit10 y 6 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB7.testBit i.val == bit10 i 6) (by decide) y)
lemma testBit_maskB8 : ∀ y : Fin 1024, maskB8.testBit y.val = bit10 y 9 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB8.testBit i.val == bit10 i 9) (by decide) y)
lemma testBit_maskB9 : ∀ y : Fin 1024, maskB9.testBit y.val = bit10 y 8 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB9.testBit i.val == bit10 i 8) (by decide) y)
lemma testBit_mask1024 : ∀ y : Fin 1024, mask1024.testBit y.val = true := fun y =>
  forall_fin1024 (fun i => mask1024.testBit i.val) (by decide) y
lemma testBit_maskFeatA : ∀ y : Fin 1024, maskFeatA.testBit y.val = featA y := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskFeatA.testBit i.val == featA i) (by decide) y)
lemma testBit_maskFeatB : ∀ y : Fin 1024, maskFeatB.testBit y.val = featB y := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskFeatB.testBit i.val == featB i) (by decide) y)
lemma testBit_maskFeatC : ∀ y : Fin 1024, maskFeatC.testBit y.val = featC y := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskFeatC.testBit i.val == featC i) (by decide) y)

lemma testBit_maskBOf (x y : Fin 1024) : (maskBOf x).testBit y.val = B10 x y := by
  unfold maskBOf B10 B10N
  change _ = xor ((bit10 x 0 && bit10 y 1) != (bit10 x 1 && bit10 y 0))
    (xor ((bit10 x 2 && bit10 y 3) != (bit10 x 3 && bit10 y 2))
    (xor ((bit10 x 4 && bit10 y 5) != (bit10 x 5 && bit10 y 4))
    (xor ((bit10 x 6 && bit10 y 7) != (bit10 x 7 && bit10 y 6))
         ((bit10 x 8 && bit10 y 9) != (bit10 x 9 && bit10 y 8)))))
  have hstep : ∀ (b : Bool) (m k : Nat),
      (if b then m ^^^ k else m).testBit y.val = xor (m.testBit y.val) (b && k.testBit y.val) := by
    intro b m k; cases b <;> simp [Nat.testBit_xor]
  have h0 : (if bit10 x 0 then maskB0 else 0).testBit y.val = (bit10 x 0 && bit10 y 1) := by
    cases bit10 x 0 <;> simp [testBit_maskB0]
  simp only [hstep, h0, testBit_maskB1, testBit_maskB2, testBit_maskB3, testBit_maskB4,
    testBit_maskB5, testBit_maskB6, testBit_maskB7, testBit_maskB8, testBit_maskB9]
  generalize (bit10 x 0 && bit10 y 1) = c0; generalize (bit10 x 1 && bit10 y 0) = c1
  generalize (bit10 x 2 && bit10 y 3) = c2; generalize (bit10 x 3 && bit10 y 2) = c3
  generalize (bit10 x 4 && bit10 y 5) = c4; generalize (bit10 x 5 && bit10 y 4) = c5
  generalize (bit10 x 6 && bit10 y 7) = c6; generalize (bit10 x 7 && bit10 y 6) = c7
  generalize (bit10 x 8 && bit10 y 9) = c8; generalize (bit10 x 9 && bit10 y 8) = c9
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> cases c9 <;> rfl

lemma testBit_blueMask (x y : Fin 1024) : (blueMask x).testBit y.val = !Q10 (xor10 x y) := by
  rw [blueMask_eq_spec]; unfold blueMaskSpec
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_maskQ0, testBit_maskBOf, Q10_xor]
  cases Q10 x <;> cases Q10 y <;> cases B10 x y <;> simp [testBit_mask1024]

lemma testBit_redAllMask (x y : Fin 1024) : (redAllMask x).testBit y.val = Q10 (xor10 x y) := by
  change (mask1024 ^^^ blueMask x).testBit y.val = Q10 (xor10 x y)
  rw [Nat.testBit_xor, testBit_mask1024, testBit_blueMask]
  cases Q10 (xor10 x y) <;> rfl

private lemma testBit_foldXorMask (l : List (Fin 1024)) (x y : Fin 1024) (acc : Nat) :
    (l.foldl (fun a f => a ||| (1 <<< (x.val ^^^ f.val))) acc).testBit y.val =
    (acc.testBit y.val || (xor10 x y ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons f tl ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hbit : (decide (x.val ^^^ f.val ≤ y.val) && (1 : Nat).testBit (y.val - (x.val ^^^ f.val))) =
        decide (xor10 x y = f) := by
      have hiff : (x.val ^^^ f.val = y.val) ↔ (xor10 x y = f) := by
        constructor
        · intro h; ext; calc (xor10 x y).val = x.val ^^^ y.val := rfl
            _ = x.val ^^^ (x.val ^^^ f.val) := by rw [← h]
            _ = f.val := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        · intro h; rw [← h]; change x.val ^^^ (x.val ^^^ y.val) = y.val
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      by_cases heq : x.val ^^^ f.val = y.val
      · simp [heq, hiff.mp heq]
      · by_cases hle : x.val ^^^ f.val ≤ y.val
        · have htb : (1 : Nat).testBit (y.val - (x.val ^^^ f.val)) = false := by
            rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
          simp [hle, htb, show xor10 x y ≠ f from fun h => heq (hiff.mpr h)]
        · simp [hle, show xor10 x y ≠ f from fun h => heq (hiff.mpr h)]
    rw [hbit]; simp [Bool.or_assoc, List.mem_cons]

lemma testBit_fMask (x y : Fin 1024) : (fMask x).testBit y.val = inF (xor10 x y) := by
  rw [fMask_eq_spec]; unfold fMaskSpec; rw [testBit_foldXorMask, Nat.zero_testBit, Bool.false_or]
  cases h : inF (xor10 x y) <;> simp [mem_FList_iff, h]

lemma testBit_wMask (x y : Fin 1024) : (wMask x).testBit y.val = inW (xor10 x y) := by
  rw [wMask_eq_spec]; unfold wMaskSpec; rw [testBit_foldXorMask, Nat.zero_testBit, Bool.false_or]
  cases h : inW (xor10 x y) <;> simp [mem_WList_iff, h]

lemma testBit_betaMaskL (x y : Fin 1024) : (betaMaskL x).testBit y.val = betaK3 x y := by
  unfold betaMaskL betaK3 betaK3N
  change _ = xor (featA x && featA y) (xor (featA x && featB y) (xor (featB x && featB y) (xor (featB x && featC y) (featC x && featC y))))
  cases ha : featA x <;> cases hb : featB x <;> cases hc : featC x <;>
  simp [Nat.testBit_xor, testBit_maskFeatA, testBit_maskFeatB, testBit_maskFeatC]

lemma testBit_betaMaskR (x y : Fin 1024) : (betaMaskR x).testBit y.val = betaK3 y x := by
  unfold betaMaskR betaK3 betaK3N
  change _ = xor (featA y && featA x) (xor (featA y && featB x) (xor (featB y && featB x) (xor (featB y && featC x) (featC y && featC x))))
  cases ha : featA x <;> cases hb : featB x <;> cases hc : featC x <;>
  simp [Nat.testBit_xor, testBit_maskFeatA, testBit_maskFeatB, testBit_maskFeatC]

lemma testBit_orientBetaMask (x y : Fin 1024) : (orientBetaMask x).testBit y.val = orientBeta x y := by
  rw [orientBetaMask_eq_spec]; unfold orientBetaMaskSpec orientBeta
  cases part10 x <;> simp [testBit_betaMaskL, testBit_betaMaskR]

lemma blueMask_lt (x : Fin 1024) : blueMask x < 2 ^ 1024 := by
  rw [blueMask_eq_spec]; unfold blueMaskSpec
  have h1 : maskBOf x < 2 ^ 1024 := by
    unfold maskBOf
    have hstep : ∀ (b : Bool) (m k : Nat), m < 2 ^ 1024 → k < 2 ^ 1024 →
        (if b then m ^^^ k else m) < 2 ^ 1024 := by
      intro b m k hm hk; cases b; exact hm; exact Nat.xor_lt_two_pow hm hk
    apply hstep _ _ _ _ maskB9_lt; apply hstep _ _ _ _ maskB8_lt
    apply hstep _ _ _ _ maskB7_lt; apply hstep _ _ _ _ maskB6_lt
    apply hstep _ _ _ _ maskB5_lt; apply hstep _ _ _ _ maskB4_lt
    apply hstep _ _ _ _ maskB3_lt; apply hstep _ _ _ _ maskB2_lt
    apply hstep _ _ _ _ maskB1_lt
    cases bit10 x 0; exact Nat.two_pow_pos 1024; exact maskB0_lt
  have h2 : (if Q10 x then mask1024 else 0) < 2 ^ 1024 := by
    cases Q10 x; exact Nat.two_pow_pos 1024; exact mask1024_lt
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow maskQ0_lt h1) h2

lemma redAllMask_lt (x : Fin 1024) : redAllMask x < 2 ^ 1024 :=
  Nat.xor_lt_two_pow mask1024_lt (blueMask_lt x)

private lemma foldXorMask_lt (l : List (Fin 1024)) (x : Fin 1024) (acc : Nat) (hacc : acc < 2 ^ 1024) :
    l.foldl (fun a f => a ||| (1 <<< (x.val ^^^ f.val))) acc < 2 ^ 1024 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons f tl ih =>
    rw [List.foldl_cons]; apply ih
    have hlt : 1 <<< (x.val ^^^ f.val) < 2 ^ 1024 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.xor_lt_two_pow (n := 10) x.isLt f.isLt)
    exact Nat.or_lt_two_pow hacc hlt

lemma fMask_lt (x : Fin 1024) : fMask x < 2 ^ 1024 := by
  rw [fMask_eq_spec]; exact foldXorMask_lt FList x 0 (Nat.two_pow_pos 1024)

lemma wMask_lt (x : Fin 1024) : wMask x < 2 ^ 1024 := by
  rw [wMask_eq_spec]; exact foldXorMask_lt WList x 0 (Nat.two_pow_pos 1024)

lemma testBit_pack2048 (a : Bool) (s d : Nat) (hs : s < 2 ^ 1024) (hd : d < 2 ^ 1024) (v : Fin 2048) :
    (pack2048 a s d).testBit v.val =
      if (a != layer2048 v) then d.testBit (base2048 v).val else s.testBit (base2048 v).val := by
  unfold pack2048 layer2048 base2048
  by_cases hv : 1024 ≤ v.val
  · have hmod : v.val % 1024 = v.val - 1024 := by omega
    have hge : v.val ≥ 1024 := hv
    have hs0 : s.testBit v.val = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hge))
    have hd0 : d.testBit v.val = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) hge))
    cases a <;> simp [hv, hmod, Nat.testBit_or, Nat.testBit_shiftLeft, hs0, hd0]
  · have hmod : v.val % 1024 = v.val := Nat.mod_eq_of_lt (by omega)
    have hlt : ¬ (1024 ≤ v.val) := hv
    cases a <;> simp [hv, hmod, Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma bool_rm1 (bF bW bQ bD bO : Bool)
    (hFQ : bF = true → bQ = true) (hWQ : bW = true → bQ = false) (hWF : bW = true → bF = false) :
    (if bD = true then xor (!bQ) bW else !bQ) =
      decide ((if bF = true then (if (bD == bO) = true then 2 else 0)
        else if bW = true then (if bD = true then 3 else 1)
        else if (!bQ) = true then 1 else 0) = 1) := by
  cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all

private lemma bool_rm2 (bF bW bQ bD bO : Bool) :
    (if bD = true then (bF && bO) else xor bF (bF && bO)) =
      decide ((if bF = true then (if (bD == bO) = true then 2 else 0)
        else if bW = true then (if bD = true then 3 else 1)
        else if (!bQ) = true then 1 else 0) = 2) := by
  cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> rfl

private lemma bool_rm3 (bF bW bQ bD bO : Bool) (hWF : bW = true → bF = false) :
    (if bD = true then bW else false) =
      decide ((if bF = true then (if (bD == bO) = true then 2 else 0)
        else if bW = true then (if bD = true then 3 else 1)
        else if (!bQ) = true then 1 else 0) = 3) := by
  cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all

private lemma bool_bm1 (bF bW bQ bD bO : Bool)
    (hFQ : bF = true → bQ = true) (hWQ : bW = true → bQ = false) :
    (if bD = true then (xor bQ bF || xor bF (bF && bO)) else (xor bQ bF || (bF && bO))) =
      decide ((match (if bF = true then (if (bD == bO) = true then 2 else 0)
        else if bW = true then (if bD = true then 3 else 1)
        else if (!bQ) = true then 1 else 0) with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) = 1) := by
  cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all

lemma testBit_rm1 (u v : Fin 2048) : (rm1 u).testBit v.val = decide (edgeTypeRed u v = 1) := by
  rw [rm1_eq_pack]; unfold edgeTypeRed
  dsimp only
  rw [testBit_pack2048 _ _ _ (blueMask_lt _) (Nat.xor_lt_two_pow (blueMask_lt _) (wMask_lt _)) v]
  simp only [Nat.testBit_xor, testBit_blueMask, testBit_wMask]
  exact bool_rm1 _ _ _ _ _ (inF_imp_Q10 _) (inW_imp_not_Q10 _) (inW_imp_not_inF _)

lemma testBit_rm2 (u v : Fin 2048) : (rm2 u).testBit v.val = decide (edgeTypeRed u v = 2) := by
  rw [rm2_eq_pack]; unfold edgeTypeRed
  dsimp only
  rw [testBit_pack2048 _ _ _
        (Nat.xor_lt_two_pow (fMask_lt _) (Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)))
        (Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)) v]
  simp only [Nat.testBit_xor, Nat.testBit_and, testBit_fMask, testBit_orientBetaMask]
  exact bool_rm2 _ _ _ _ _

lemma testBit_rm3 (u v : Fin 2048) : (rm3 u).testBit v.val = decide (edgeTypeRed u v = 3) := by
  rw [rm3_eq_pack]; unfold edgeTypeRed
  dsimp only
  rw [testBit_pack2048 _ _ _ (Nat.two_pow_pos 1024) (wMask_lt _) v]
  simp only [Nat.zero_testBit, testBit_wMask]
  exact bool_rm3 _ _ _ _ _ (inW_imp_not_inF _)

lemma testBit_rm13 (u v : Fin 2048) :
    (rm13 u).testBit v.val = (decide (edgeTypeRed u v = 1) || decide (edgeTypeRed u v = 3)) := by
  have heq : (rm13 u).testBit v.val = ((rm1 u).testBit v.val || (rm3 u).testBit v.val) := by
    rw [rm13_eq_pack, rm1_eq_pack, rm3_eq_pack]
    have h1 : (blueMask (base2048 u) ||| (blueMask (base2048 u) <<< 1024)) =
        pack2048 (layer2048 u) (blueMask (base2048 u)) (blueMask (base2048 u)) := by
      unfold pack2048; cases layer2048 u <;> rfl
    rw [h1, testBit_pack2048 _ _ _ (blueMask_lt _) (blueMask_lt _) v,
        testBit_pack2048 _ _ _ (blueMask_lt _) (Nat.xor_lt_two_pow (blueMask_lt _) (wMask_lt _)) v,
        testBit_pack2048 _ _ _ (Nat.two_pow_pos 1024) (wMask_lt _) v]
    simp only [Nat.testBit_xor, Nat.zero_testBit, testBit_blueMask, testBit_wMask]
    have haux : ∀ bW bQ bD : Bool, (bW = true → bQ = false) →
        (if bD = true then !bQ else !bQ) = ((if bD = true then xor (!bQ) bW else !bQ) || (if bD = true then bW else false)) := by
      intro bW bQ bD h; cases bW <;> cases bQ <;> cases bD <;> simp_all
    exact haux _ _ _ (inW_imp_not_Q10 _)
  rw [heq, testBit_rm1, testBit_rm3]

lemma testBit_rmA (u v : Fin 2048) : (rmA u).testBit v.val = decide (edgeTypeRed u v ≠ 0) := by
  have heq : (rmA u).testBit v.val = ((rm13 u).testBit v.val || (rm2 u).testBit v.val) := by
    rw [rmA_eq_pack, rm13_eq_pack, rm2_eq_pack]
    have hfb : (fMask (base2048 u) &&& orientBetaMask (base2048 u)) < 2 ^ 1024 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)
    have hf0 : (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (fMask_lt _) hfb
    have h1 : (blueMask (base2048 u) ||| (blueMask (base2048 u) <<< 1024)) =
        pack2048 (layer2048 u) (blueMask (base2048 u)) (blueMask (base2048 u)) := by
      unfold pack2048; cases layer2048 u <;> rfl
    rw [h1, testBit_pack2048 _ _ _ (Nat.or_lt_two_pow (blueMask_lt _) hf0) (Nat.or_lt_two_pow (blueMask_lt _) hfb) v,
        testBit_pack2048 _ _ _ (blueMask_lt _) (blueMask_lt _) v, testBit_pack2048 _ _ _ hf0 hfb v]
    clear hfb hf0 h1
    cases (layer2048 u != layer2048 v) <;> simp [Nat.testBit_or]
  rw [heq, testBit_rm13, testBit_rm2]
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

lemma testBit_bm1 (u v : Fin 2048) : (bm1 u).testBit v.val = decide (edgeTypeBlue u v = 1) := by
  have heq : (bm1 u).testBit v.val = !(rmA u).testBit v.val := by
    rw [bm1_eq_pack, rmA_eq_pack]
    have hfb : (fMask (base2048 u) &&& orientBetaMask (base2048 u)) < 2 ^ 1024 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)
    have hf0 : (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (fMask_lt _) hfb
    have hq1nf : (redAllMask (base2048 u) ^^^ fMask (base2048 u)) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (redAllMask_lt _) (fMask_lt _)
    rw [testBit_pack2048 _ _ _ (Nat.or_lt_two_pow hq1nf hfb) (Nat.or_lt_two_pow hq1nf hf0) v,
        testBit_pack2048 _ _ _ (Nat.or_lt_two_pow (blueMask_lt _) hf0) (Nat.or_lt_two_pow (blueMask_lt _) hfb) v]
    clear hfb hf0 hq1nf
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_redAllMask, testBit_blueMask,
      testBit_fMask, testBit_orientBetaMask]
    have haux : ∀ bF bQ bD bO : Bool, (bF = true → bQ = true) →
        (if bD = true then (xor bQ bF || xor bF (bF && bO)) else (xor bQ bF || (bF && bO))) =
        !(if bD = true then (!bQ || (bF && bO)) else (!bQ || xor bF (bF && bO))) := by
      intro bF bQ bD bO h; cases bF <;> cases bQ <;> cases bD <;> cases bO <;> simp_all
    exact haux _ _ _ _ (inF_imp_Q10 _)
  rw [heq, testBit_rmA]
  unfold edgeTypeBlue
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega

lemma testBit_bm2 (u v : Fin 2048) : (bm2 u).testBit v.val = decide (edgeTypeBlue u v = 2) := by
  change (rm2 u).testBit v.val = decide (edgeTypeBlue u v = 2)
  unfold edgeTypeBlue
  rw [testBit_rm2]
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega

lemma testBit_bm3 (u v : Fin 2048) : (bm3 u).testBit v.val = decide (edgeTypeBlue u v = 3) := by
  change (rm3 u).testBit v.val = decide (edgeTypeBlue u v = 3)
  unfold edgeTypeBlue
  rw [testBit_rm3]
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega

lemma testBit_bm13 (u v : Fin 2048) :
    (bm13 u).testBit v.val = (decide (edgeTypeBlue u v = 1) || decide (edgeTypeBlue u v = 3)) := by
  have heq : (bm13 u).testBit v.val = ((bm1 u).testBit v.val || (bm3 u).testBit v.val) := by
    change (bm13 u).testBit v.val = ((bm1 u).testBit v.val || (rm3 u).testBit v.val)
    rw [bm13_eq_pack, bm1_eq_pack, rm3_eq_pack]
    have hfb : (fMask (base2048 u) &&& orientBetaMask (base2048 u)) < 2 ^ 1024 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)
    have hf0 : (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (fMask_lt _) hfb
    have hq1nf : (redAllMask (base2048 u) ^^^ fMask (base2048 u)) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (redAllMask_lt _) (fMask_lt _)
    rw [testBit_pack2048 _ _ _ (Nat.or_lt_two_pow hq1nf hfb) (Nat.or_lt_two_pow (Nat.or_lt_two_pow hq1nf hf0) (wMask_lt _)) v,
        testBit_pack2048 _ _ _ (Nat.or_lt_two_pow hq1nf hfb) (Nat.or_lt_two_pow hq1nf hf0) v,
        testBit_pack2048 _ _ _ (Nat.two_pow_pos 1024) (wMask_lt _) v]
    clear hfb hf0 hq1nf
    cases (layer2048 u != layer2048 v) <;> simp [Nat.testBit_or]
  rw [heq, testBit_bm1, testBit_bm3]

lemma testBit_bmA (u v : Fin 2048) : (bmA u).testBit v.val = decide (edgeTypeBlue u v ≠ 0) := by
  have heq : (bmA u).testBit v.val = ((bm13 u).testBit v.val || (bm2 u).testBit v.val) := by
    change (bmA u).testBit v.val = ((bm13 u).testBit v.val || (rm2 u).testBit v.val)
    rw [bmA_eq_pack, bm13_eq_pack, rm2_eq_pack]
    have hfb : (fMask (base2048 u) &&& orientBetaMask (base2048 u)) < 2 ^ 1024 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (fMask_lt _)
    have hf0 : (fMask (base2048 u) ^^^ (fMask (base2048 u) &&& orientBetaMask (base2048 u))) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (fMask_lt _) hfb
    have hq1nf : (redAllMask (base2048 u) ^^^ fMask (base2048 u)) < 2 ^ 1024 :=
      Nat.xor_lt_two_pow (redAllMask_lt _) (fMask_lt _)
    rw [testBit_pack2048 _ _ _ (redAllMask_lt _) (Nat.or_lt_two_pow (redAllMask_lt _) (wMask_lt _)) v,
        testBit_pack2048 _ _ _ (Nat.or_lt_two_pow hq1nf hfb) (Nat.or_lt_two_pow (Nat.or_lt_two_pow hq1nf hf0) (wMask_lt _)) v,
        testBit_pack2048 _ _ _ hf0 hfb v]
    clear hfb hf0 hq1nf
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_redAllMask, testBit_fMask,
      testBit_wMask, testBit_orientBetaMask]
    have haux : ∀ bF bW bQ bD bO : Bool, (bF = true → bQ = true) →
        (if bD = true then (bQ || bW) else bQ) =
        ((if bD = true then ((xor bQ bF || xor bF (bF && bO)) || bW) else (xor bQ bF || (bF && bO))) ||
         (if bD = true then (bF && bO) else xor bF (bF && bO))) := by
      intro bF bW bQ bD bO h; cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all
    exact haux _ _ _ _ _ (inF_imp_Q10 _)
  rw [heq, testBit_bm13, testBit_bm2]
  unfold edgeTypeBlue
  have hlt := edgeTypeRed_lt4 u v
  match h : edgeTypeRed u v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega

end RamseyK7
