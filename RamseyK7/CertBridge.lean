import RamseyK7.FirstMoment
import RamseyK7.LeafEval
import RamseyK7.CertO10
import RamseyK7.CertBlueW1279
import RamseyK7.CertBlueW1039
import RamseyK7.CertBlueF
import RamseyK7.CertRedF
import RamseyK7.CertRedW
import Mathlib.Data.Fin.VecNotation

/-!
# End-to-End Bridge from Pure-Kernel Certificates to `monoPhi 7 (W2048_bd q r) = Phi7_2048 q r`

Stitches all 6 pure-kernel certificate modules (`CertO10`, `CertBlueW1279`, `CertBlueW1039`,
`CertBlueF`, `CertRedF`, `CertRedW`), proves vertex-transitivity, edge-orbit transitivity,
21-pair double-counting, and 64-to-1 layer projection onto `O^-(10,2)`, and extracts the exact
62-term bivariate polynomial (`39` Red + `23` Blue) for `monoPhi 7 (W2048_bd q r)`.
-/

namespace RamseyK7

set_option exponentiation.threshold 4096
set_option maxRecDepth 1024
set_option linter.constructorNameAsVariable false

open Finset BigOperators

/-! ### Part 1: Stitching the 6 Pure-Kernel Certificates -/

def checkO10Depth : Nat → O10TreeN → Bool
  | 0, .leaf _ _ => true
  | d + 1, .node _ _ _ _ cs => cs.all (checkO10Depth d)
  | _, _ => false

lemma o10UniformDepth_of_check : ∀ (d : Nat) (t : O10TreeN), checkO10Depth d t = true → O10UniformDepth d t
  | 0, .leaf _ _, _ => by unfold O10UniformDepth; rfl
  | 0, .node _ _ _ _ _, h => by simp [checkO10Depth] at h
  | d + 1, .leaf _ _, h => by simp [checkO10Depth] at h
  | d + 1, .node _ _ _ _ cs, h => by
    unfold checkO10Depth at h
    rw [List.all_eq_true] at h
    unfold O10UniformDepth
    exact ⟨d, rfl, fun c hc => o10UniformDepth_of_check d c (h c hc)⟩

private lemma blueMask_refl_inv (w : Fin 1024) (hQ : Q10 w = true) (x y : Fin 1024) :
    (blueMask (refl10 w x)).testBit (refl10 w y).val = (blueMask x).testBit y.val := by
  rw [testBit_blueMask, testBit_blueMask, ← refl10_linear, refl10_Q10 w hQ]

private lemma redAllMask_refl_inv (w : Fin 1024) (hQ : Q10 w = true) (x y : Fin 1024) :
    (redAllMask (refl10 w x)).testBit (refl10 w y).val = (redAllMask x).testBit y.val := by
  rw [testBit_redAllMask, testBit_redAllMask, ← refl10_linear, refl10_Q10 w hQ]

theorem o10Sum_R0_eq : o10Sum blueMask 5 (mask1024 &&& blueMask 0) = 349145399296 := by
  have h := evalO10TreeN_eq blueMaskN blueMask (fun _ => rfl) blueMask_refl_inv
    certO10R0 5 [] mask1024 349145399296 (o10UniformDepth_of_check 5 certO10R0 (by decide))
    (fun w _ _ u => by simp [testBit_mask1024]) eval_o10_R0_ok
  obtain ⟨hr, heq⟩ := h
  have h1 : (o10Root certO10R0).2 = 1 := rfl
  have h0 : (⟨(o10Root certO10R0).1, hr⟩ : Fin 1024) = 0 := Fin.ext rfl
  rw [h1, one_mul, h0] at heq
  exact heq.symm

theorem o10Sum_B0_eq : o10Sum redAllMask 5 (mask1024 &&& redAllMask 0) = 416922992640 := by
  have h := evalO10TreeN_eq redAllMaskN redAllMask (fun _ => rfl) redAllMask_refl_inv
    certO10B0 5 [] mask1024 416922992640 (o10UniformDepth_of_check 5 certO10B0 (by decide))
    (fun w _ _ u => by simp [testBit_mask1024]) eval_o10_B0_ok
  obtain ⟨hr, heq⟩ := h
  have h1 : (o10Root certO10B0).2 = 1 := rfl
  have h0 : (⟨(o10Root certO10B0).1, hr⟩ : Fin 1024) = 0 := Fin.ext rfl
  rw [h1, one_mul, h0] at heq
  exact heq.symm

private lemma baseAut_mode (mode : Nat) (idx : Nat) : IsModeAut mode (baseAut2048 idx) :=
  (isAut2048_baseAut idx).toModeAut mode

private lemma redWAut_mode0 (idx : Nat) : IsModeAut 0 (redWAut2048 idx) :=
  (isAutRedW_redWAut2048 idx).toModeAut0

/-- Syntactic bridge to `sumL2_eq_of_L1_cert` so the kernel NEVER unfolds `evalL2ChunkL4` or `checkOrbitTreesN`! -/
private lemma sumL2_of_cert (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool) (mAN : Nat → Nat) (hmAN : modeMAN mode = mAN)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (n0 n1 n2 : Nat) (v0 v1 r1 : Fin 2048)
    (hn0 : v0.val = n0) (hn1 : v1.val = n1) (hn2 : r1.val = n2)
    (words1 : List (List Nat)) (orbits2 : List (Nat × Nat × List (Nat × Option Nat)))
    (children2 cs : List L2NodeL4) (hcs : children2 = cs) (val : Nat)
    (hmode_coset : useCoset = true → mode = 0)
    (hcheck : (n2 < 2048 && checkStabN prim n0 n1 [n2] words1 &&
      checkOrbitTreesN prim words1
        (if useCoset then fun u =>
          (((((1 <<< cidOfN (n0 &&& 1023)) ||| (1 <<< cidOfN (n1 &&& 1023))) |||
             (1 <<< cidOfN (n2 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0
         else fun _ => false)
        ((mAN n0 &&& mAN n1) &&& mAN n2) orbits2 &&
      ((orbits2.map fun o => (o.1, o.2.1)) == (children2.map fun c => (c.r2, c.m2)))) = true)
    (hchunk : evalL2ChunkL4 prim mAN mode useCoset n0 n1 n2
      ((mAN n0 &&& mAN n1) &&& mAN n2)
      (((1 <<< cidOfN (n0 &&& 1023)) ||| (1 <<< cidOfN (n1 &&& 1023))) |||
        (1 <<< cidOfN (n2 &&& 1023)))
      cs = some val) :
    sumL2 mode v0 v1 r1 = val := by
  subst hmAN hn0 hn1 hn2 hcs
  exact sumL2_eq_of_L1_cert prim primFin mode useCoset hprim haut v0 v1 r1 words1 orbits2 children2 val hmode_coset hcheck hchunk

/-- Syntactic bridge to `sumL1_eq_of_L0_cert` so the kernel NEVER unfolds `checkOrbitTreesN`! -/
private lemma sumL1_of_cert (prim : Nat → Nat → Nat) (primFin : Nat → Fin 2048 → Fin 2048)
    (mode : Nat) (useCoset : Bool) (mAN : Nat → Nat) (hmAN : modeMAN mode = mAN)
    (hprim : ∀ idx (u : Fin 2048), prim idx u.val = (primFin idx u).val)
    (haut : ∀ idx, IsModeAut mode (primFin idx))
    (n0 n1 : Nat) (v0 v1 : Fin 2048)
    (hn0 : v0.val = n0) (hn1 : v1.val = n1)
    (words0 : List (List Nat)) (orbits1 : List (Nat × Nat × List (Nat × Option Nat)))
    (l1Specs : List (Nat × Nat))
    (hmode_coset : useCoset = true → mode = 0)
    (hcheck : (n0 < 2048 && n1 < 2048 && checkStabN prim n0 n1 [] words0 &&
      checkOrbitTreesN prim words0
        (if useCoset then fun u =>
          ((((1 <<< cidOfN (n0 &&& 1023)) ||| (1 <<< cidOfN (n1 &&& 1023))) >>> cidOfN (u &&& 1023)) &&& 1) == 0
         else fun _ => false)
        (mAN n0 &&& mAN n1) orbits1 &&
      ((orbits1.map fun o => (o.1, o.2.1)) == l1Specs)) = true) :
    sumL1 mode v0 v1 = (l1Specs.map fun p => if h : p.1 < 2048 then p.2 * sumL2 mode v0 v1 ⟨p.1, h⟩ else 0).sum := by
  subst hmAN hn0 hn1
  exact sumL1_eq_of_L0_cert prim primFin mode useCoset hprim haut v0 v1 words0 orbits1 l1Specs hmode_coset hcheck

/-- Polymorphic combinator so Lean NEVER unfolds `sumL2` during `rw`/`simp`! -/
private lemma sum_cons_term (f : Fin 2048 → Nat) (n m : Nat) (r1 : Fin 2048) (hn : n < 2048)
    (hr : r1.val = n) (val : Nat) (heq : f r1 = val)
    (rest : List (Nat × Nat)) (rsum : Nat)
    (hrest : (rest.map fun p => if h : p.1 < 2048 then p.2 * f ⟨p.1, h⟩ else 0).sum = rsum) :
    (((n, m) :: rest).map fun p => if h : p.1 < 2048 then p.2 * f ⟨p.1, h⟩ else 0).sum = m * val + rsum := by
  simp only [List.map_cons, List.sum_cons, dif_pos hn]
  rw [show (⟨n, hn⟩ : Fin 2048) = r1 from Fin.ext hr.symm, heq, hrest]

private lemma sum_single_term (f : Fin 2048 → Nat) (n m : Nat) (r1 : Fin 2048) (hn : n < 2048)
    (hr : r1.val = n) (val : Nat) (heq : f r1 = val) :
    (([(n, m)] : List (Nat × Nat)).map fun p => if h : p.1 < 2048 then p.2 * f ⟨p.1, h⟩ else 0).sum = m * val := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dif_pos hn]
  rw [show (⟨n, hn⟩ : Fin 2048) = r1 from Fin.ext hr.symm, heq]

theorem sumL1_BlueW1279_eq : sumL1 1 0 1279 = targetBlueW1279 := by
  have h0 : sumL2 1 0 1279 3 = targetBlueW1279_0 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1279 3 0 1279 3 rfl rfl rfl words1_BlueW1279_0 orbits2_BlueW1279_0 children2_BlueW1279_0 chunkBlueW1279_0 rfl
      targetBlueW1279_0 (by simp) check_L1_BlueW1279_0_ok eval_BlueW1279_c0_ok
  have h1 : sumL2 1 0 1279 23 = targetBlueW1279_1 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1279 23 0 1279 23 rfl rfl rfl words1_BlueW1279_1 orbits2_BlueW1279_1 children2_BlueW1279_1 chunkBlueW1279_1 rfl
      targetBlueW1279_1 (by simp) check_L1_BlueW1279_1_ok eval_BlueW1279_c1_ok
  have hl0 := sumL1_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
    0 1279 0 1279 rfl rfl words0_BlueW1279 orbits1_BlueW1279 [(3, 96), (23, 384)] (by simp) check_L0_BlueW1279_ok
  have hsum :=
    sum_cons_term (sumL2 1 0 1279) 3 96 3 (by omega) rfl _ h0 _ _
      (sum_single_term (sumL2 1 0 1279) 23 384 23 (by omega) rfl _ h1)
  exact (hl0.trans hsum).trans target_BlueW1279_eq

theorem sumL1_BlueW1039_eq : sumL1 1 0 1039 = targetBlueW1039 := by
  have h0 : sumL2 1 0 1039 3 = targetBlueW1039_0 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1039 3 0 1039 3 rfl rfl rfl words1_BlueW1039_0 orbits2_BlueW1039_0 children2_BlueW1039_0 chunkBlueW1039_0 rfl
      targetBlueW1039_0 (by simp) check_L1_BlueW1039_0_ok eval_BlueW1039_c0_ok
  have h1 : sumL2 1 0 1039 19 = targetBlueW1039_1 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1039 19 0 1039 19 rfl rfl rfl words1_BlueW1039_1 orbits2_BlueW1039_1 children2_BlueW1039_1 chunkBlueW1039_1 rfl
      targetBlueW1039_1 (by simp) check_L1_BlueW1039_1_ok eval_BlueW1039_c1_ok
  have h2 : sumL2 1 0 1039 53 = targetBlueW1039_2 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1039 53 0 1039 53 rfl rfl rfl words1_BlueW1039_2 orbits2_BlueW1039_2 children2_BlueW1039_2 chunkBlueW1039_2 rfl
      targetBlueW1039_2 (by simp) check_L1_BlueW1039_2_ok eval_BlueW1039_c2_ok
  have h3 : sumL2 1 0 1039 83 = targetBlueW1039_3 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1039 83 0 1039 83 rfl rfl rfl words1_BlueW1039_3 orbits2_BlueW1039_3 children2_BlueW1039_3 chunkBlueW1039_3 rfl
      targetBlueW1039_3 (by simp) check_L1_BlueW1039_3_ok eval_BlueW1039_c3_ok
  have h4 : sumL2 1 0 1039 117 = targetBlueW1039_4 :=
    sumL2_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
      0 1039 117 0 1039 117 rfl rfl rfl words1_BlueW1039_4 orbits2_BlueW1039_4 children2_BlueW1039_4 chunkBlueW1039_4 rfl
      targetBlueW1039_4 (by simp) check_L1_BlueW1039_4_ok eval_BlueW1039_c4_ok
  have hl0 := sumL1_of_cert applyBasePrimN baseAut2048 1 false bm13N rfl applyBasePrimN_eq (baseAut_mode 1)
    0 1039 0 1039 rfl rfl words0_BlueW1039 orbits1_BlueW1039 [(3, 96), (19, 128), (53, 64), (83, 64), (117, 128)]
    (by simp) check_L0_BlueW1039_ok
  have hsum :=
    sum_cons_term (sumL2 1 0 1039) 3 96 3 (by omega) rfl _ h0 _ _
      (sum_cons_term (sumL2 1 0 1039) 19 128 19 (by omega) rfl _ h1 _ _
        (sum_cons_term (sumL2 1 0 1039) 53 64 53 (by omega) rfl _ h2 _ _
          (sum_cons_term (sumL2 1 0 1039) 83 64 83 (by omega) rfl _ h3 _ _
            (sum_single_term (sumL2 1 0 1039) 117 128 117 (by omega) rfl _ h4))))
  have hcomb := hl0.trans hsum
  simp only [← Nat.add_assoc] at hcomb
  exact hcomb.trans target_BlueW1039_eq

theorem sumL1_BlueF_eq : sumL1 3 0 256 = targetBlueF := by
  have hc0 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_BlueF_c0_ok eval_BlueF_c1_ok
  have hc1 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_BlueF_c2_ok eval_BlueF_c3_ok
  have hc2 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_BlueF_c4_ok eval_BlueF_c5_ok
  have hc3 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_BlueF_c6_ok eval_BlueF_c7_ok
  have h0 : sumL2 3 0 256 512 = targetBlueF_0 + targetBlueF_1 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 512 0 256 512 rfl rfl rfl words1_BlueF_0 orbits2_BlueF_0 children2_BlueF_0 (chunkBlueF_0 ++ chunkBlueF_1) rfl
      _ (by simp) check_L1_BlueF_0_ok hc0
  have h1 : sumL2 3 0 256 513 = targetBlueF_2 + targetBlueF_3 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 513 0 256 513 rfl rfl rfl words1_BlueF_1 orbits2_BlueF_1 children2_BlueF_1 (chunkBlueF_2 ++ chunkBlueF_3) rfl
      _ (by simp) check_L1_BlueF_1_ok hc1
  have h2 : sumL2 3 0 256 517 = targetBlueF_4 + targetBlueF_5 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 517 0 256 517 rfl rfl rfl words1_BlueF_2 orbits2_BlueF_2 children2_BlueF_2 (chunkBlueF_4 ++ chunkBlueF_5) rfl
      _ (by simp) check_L1_BlueF_2_ok hc2
  have h3 : sumL2 3 0 256 853 = targetBlueF_6 + targetBlueF_7 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 853 0 256 853 rfl rfl rfl words1_BlueF_3 orbits2_BlueF_3 children2_BlueF_3 (chunkBlueF_6 ++ chunkBlueF_7) rfl
      _ (by simp) check_L1_BlueF_3_ok hc3
  have h4 : sumL2 3 0 256 1039 = targetBlueF_8 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 1039 0 256 1039 rfl rfl rfl words1_BlueF_4 orbits2_BlueF_4 children2_BlueF_4 chunkBlueF_8 rfl
      _ (by simp) check_L1_BlueF_4_ok eval_BlueF_c8_ok
  have h5 : sumL2 3 0 256 1279 = targetBlueF_9 :=
    sumL2_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
      0 256 1279 0 256 1279 rfl rfl rfl words1_BlueF_5 orbits2_BlueF_5 children2_BlueF_5 chunkBlueF_9 rfl
      _ (by simp) check_L1_BlueF_5_ok eval_BlueF_c9_ok
  have hl0 := sumL1_of_cert applyBasePrimN baseAut2048 3 false bmAN rfl applyBasePrimN_eq (baseAut_mode 3)
    0 256 0 256 rfl rfl words0_BlueF orbits1_BlueF [(512, 48), (513, 256), (517, 192), (853, 48), (1039, 12), (1279, 2)]
    (by simp) check_L0_BlueF_ok
  have hsum :=
    sum_cons_term (sumL2 3 0 256) 512 48 512 (by omega) rfl _ h0 _ _
      (sum_cons_term (sumL2 3 0 256) 513 256 513 (by omega) rfl _ h1 _ _
        (sum_cons_term (sumL2 3 0 256) 517 192 517 (by omega) rfl _ h2 _ _
          (sum_cons_term (sumL2 3 0 256) 853 48 853 (by omega) rfl _ h3 _ _
            (sum_cons_term (sumL2 3 0 256) 1039 12 1039 (by omega) rfl _ h4 _ _
              (sum_single_term (sumL2 3 0 256) 1279 2 1279 (by omega) rfl _ h5)))))
  have hcomb := hl0.trans hsum
  simp only [← Nat.add_assoc] at hcomb
  exact hcomb.trans target_BlueF_eq

theorem sumL1_RedF_eq : sumL1 2 0 256 = targetRedF := by
  have hc0 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c0_ok eval_RedF_c1_ok
  have hc1 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
      (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
        (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
          (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c2_ok eval_RedF_c3_ok)
          eval_RedF_c4_ok) eval_RedF_c5_ok) eval_RedF_c6_ok) eval_RedF_c7_ok
  have hc2 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c8_ok eval_RedF_c9_ok
  have hc3 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
      (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
        (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c10_ok eval_RedF_c11_ok)
        eval_RedF_c12_ok) eval_RedF_c13_ok) eval_RedF_c14_ok
  have hc4 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c15_ok eval_RedF_c16_ok) eval_RedF_c17_ok
  have hc5 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c18_ok eval_RedF_c19_ok) eval_RedF_c20_ok
  have hc6 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
      (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
        (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedF_c21_ok eval_RedF_c22_ok)
        eval_RedF_c23_ok) eval_RedF_c24_ok) eval_RedF_c25_ok
  have h0 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 0 0 256 0 rfl rfl rfl words1_RedF_0 orbits2_RedF_0 children2_RedF_0 _
    rfl _ (by simp) check_L1_RedF_0_ok hc0
  have h1 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 15 0 256 15 rfl rfl rfl words1_RedF_1 orbits2_RedF_1 children2_RedF_1 _
    (by unfold children2_RedF_1; simp only [List.append_assoc]) _ (by simp) check_L1_RedF_1_ok hc1
  have h2 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 255 0 256 255 rfl rfl rfl words1_RedF_2 orbits2_RedF_2 children2_RedF_2 _
    rfl _ (by simp) check_L1_RedF_2_ok hc2
  have h3 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 515 0 256 515 rfl rfl rfl words1_RedF_3 orbits2_RedF_3 children2_RedF_3 _
    (by unfold children2_RedF_3; simp only [List.append_assoc]) _ (by simp) check_L1_RedF_3_ok hc3
  have h4 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 519 0 256 519 rfl rfl rfl words1_RedF_4 orbits2_RedF_4 children2_RedF_4 _
    (by unfold children2_RedF_4; simp only [List.append_assoc]) _ (by simp) check_L1_RedF_4_ok hc4
  have h5 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 535 0 256 535 rfl rfl rfl words1_RedF_5 orbits2_RedF_5 children2_RedF_5 _
    (by unfold children2_RedF_5; simp only [List.append_assoc]) _ (by simp) check_L1_RedF_5_ok hc5
  have h6 := sumL2_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 575 0 256 575 rfl rfl rfl words1_RedF_6 orbits2_RedF_6 children2_RedF_6 _
    (by unfold children2_RedF_6; simp only [List.append_assoc]) _ (by simp) check_L1_RedF_6_ok hc6
  have hl0 := sumL1_of_cert applyBasePrimN baseAut2048 2 false rmAN rfl applyBasePrimN_eq (baseAut_mode 2)
    0 256 0 256 rfl rfl words0_RedF orbits1_RedF [(0, 2), (15, 12), (255, 2), (515, 16), (519, 256), (535, 192), (575, 16)]
    (by simp) check_L0_RedF_ok
  have hsum :=
    sum_cons_term (sumL2 2 0 256) 0 2 0 (by omega) rfl _ h0 _ _
      (sum_cons_term (sumL2 2 0 256) 15 12 15 (by omega) rfl _ h1 _ _
        (sum_cons_term (sumL2 2 0 256) 255 2 255 (by omega) rfl _ h2 _ _
          (sum_cons_term (sumL2 2 0 256) 515 16 515 (by omega) rfl _ h3 _ _
            (sum_cons_term (sumL2 2 0 256) 519 256 519 (by omega) rfl _ h4 _ _
              (sum_cons_term (sumL2 2 0 256) 535 192 535 (by omega) rfl _ h5 _ _
                (sum_single_term (sumL2 2 0 256) 575 16 575 (by omega) rfl _ h6))))))
  have hcomb := hl0.trans hsum
  simp only [← Nat.add_assoc] at hcomb
  exact hcomb.trans target_RedF_eq

theorem sumL1_RedW_eq : sumL1 0 0 1039 = targetRedW := by
  have hc1 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedW_c1_ok eval_RedW_c2_ok
  have hc3 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedW_c4_ok eval_RedW_c5_ok
  have hc4 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedW_c6_ok eval_RedW_c7_ok
  have hc5 := evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
    (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _
      (evalL2ChunkL4_append _ _ _ _ _ _ _ _ _ _ _ _ _ eval_RedW_c8_ok eval_RedW_c9_ok)
      eval_RedW_c10_ok) eval_RedW_c11_ok
  have h0 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 0 0 1039 0 rfl rfl rfl words1_RedW_0 orbits2_RedW_0 children2_RedW_0 chunkRedW_0 rfl _
    (fun _ => rfl) check_L1_RedW_0_ok eval_RedW_c0_ok
  have h1 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 5 0 1039 5 rfl rfl rfl words1_RedW_1 orbits2_RedW_1 children2_RedW_1 _
    rfl _ (fun _ => rfl) check_L1_RedW_1_ok hc1
  have h2 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 15 0 1039 15 rfl rfl rfl words1_RedW_2 orbits2_RedW_2 children2_RedW_2 chunkRedW_3 rfl _
    (fun _ => rfl) check_L1_RedW_2_ok eval_RedW_c3_ok
  have h3 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 16 0 1039 16 rfl rfl rfl words1_RedW_3 orbits2_RedW_3 children2_RedW_3 _
    rfl _ (fun _ => rfl) check_L1_RedW_3_ok hc3
  have h4 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 51 0 1039 51 rfl rfl rfl words1_RedW_4 orbits2_RedW_4 children2_RedW_4 _
    rfl _ (fun _ => rfl) check_L1_RedW_4_ok hc4
  have h5 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 85 0 1039 85 rfl rfl rfl words1_RedW_5 orbits2_RedW_5 children2_RedW_5 _
    (by unfold children2_RedW_5; simp only [List.append_assoc]) _ (fun _ => rfl) check_L1_RedW_5_ok hc5
  have h6 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 240 0 1039 240 rfl rfl rfl words1_RedW_6 orbits2_RedW_6 children2_RedW_6 chunkRedW_12 rfl _
    (fun _ => rfl) check_L1_RedW_6_ok eval_RedW_c12_ok
  have h7 := sumL2_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 255 0 1039 255 rfl rfl rfl words1_RedW_7 orbits2_RedW_7 children2_RedW_7 chunkRedW_13 rfl _
    (fun _ => rfl) check_L1_RedW_7_ok eval_RedW_c13_ok
  have hl0 := sumL1_of_cert applyRedWPrimN redWAut2048 0 true rm13N rfl applyRedWPrimN_eq redWAut_mode0
    0 1039 0 1039 rfl rfl words0_RedW orbits1_RedW [(0, 2), (5, 128), (15, 2), (16, 256), (51, 8), (85, 80), (240, 2), (255, 2)]
    (fun _ => rfl) check_L0_RedW_ok
  have hsum :=
    sum_cons_term (sumL2 0 0 1039) 0 2 0 (by omega) rfl _ h0 _ _
      (sum_cons_term (sumL2 0 0 1039) 5 128 5 (by omega) rfl _ h1 _ _
        (sum_cons_term (sumL2 0 0 1039) 15 2 15 (by omega) rfl _ h2 _ _
          (sum_cons_term (sumL2 0 0 1039) 16 256 16 (by omega) rfl _ h3 _ _
            (sum_cons_term (sumL2 0 0 1039) 51 8 51 (by omega) rfl _ h4 _ _
              (sum_cons_term (sumL2 0 0 1039) 85 80 85 (by omega) rfl _ h5 _ _
                (sum_cons_term (sumL2 0 0 1039) 240 2 240 (by omega) rfl _ h6 _ _
                  (sum_single_term (sumL2 0 0 1039) 255 2 255 (by omega) rfl _ h7)))))))
  have hcomb := hl0.trans hsum
  simp only [← Nat.add_assoc] at hcomb
  exact hcomb.trans target_RedW_eq

/-! ### Part 2: 7-Tuple Counts, Packed Extraction, and Vertex/Edge Transitivity -/

def isValid7 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) : Prop :=
  ∀ p ∈ orderedPairs 7, T (f p.1) (f p.2) ≠ 0

instance decIsValid7 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) :
    Decidable (isValid7 T f) := by unfold isValid7; infer_instance

def degA7 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) : Nat :=
  ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = 2).card

def degB7 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) : Nat :=
  ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = 3).card

lemma card_orderedPairs7 : (orderedPairs 7).card = 21 := by decide

lemma degA7_lt22 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) : degA7 T f < 22 := by
  have hle : degA7 T f ≤ (orderedPairs 7).card := Finset.card_filter_le _ _
  rw [card_orderedPairs7] at hle; omega

lemma degB7_lt22 (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) : degB7 T f < 22 := by
  have hle : degB7 T f ≤ (orderedPairs 7).card := Finset.card_filter_le _ _
  rw [card_orderedPairs7] at hle; omega

def count0 (T : Fin 2048 → Fin 2048 → Nat) (a b : Nat) : Nat :=
  (Finset.univ.filter fun f : Fin 7 → Fin 2048 =>
    f 0 = 0 ∧ isValid7 T f ∧ degA7 T f = a ∧ degB7 T f = b).card

def countEdge (T : Fin 2048 → Fin 2048 → Nat) (v0 v1 : Fin 2048) (a b : Nat) : Nat :=
  (Finset.univ.filter fun f : Fin 7 → Fin 2048 =>
    f 0 = v0 ∧ f 1 = v1 ∧ isValid7 T f ∧ degA7 T f = a ∧ degB7 T f = b).card

private def orderedPairs7List : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
   (1,2),(1,3),(1,4),(1,5),(1,6),
   (2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),
   (4,5),(4,6),(5,6)]

private lemma orderedPairs7_eq : orderedPairs 7 = orderedPairs7List.toFinset := by decide

private lemma orderedPairs7List_nodup : orderedPairs7List.Nodup := by decide

private lemma degAB7_eq_leaf (T : Fin 2048 → Fin 2048 → Nat) (f : Fin 7 → Fin 2048) :
    let (qb, rb) := baseQR5 T (f 0) (f 1) (f 2) (f 3) (f 4)
    let (qu, ru) := degQR5 T (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    let (qv, rv) := degQR5 T (f 0) (f 1) (f 2) (f 3) (f 4) (f 6)
    degA7 T f = qb + qu + qv + (if T (f 5) (f 6) = 2 then 1 else 0) ∧
    degB7 T f = rb + ru + rv + (if T (f 5) (f 6) = 3 then 1 else 0) := by
  have hcard : ∀ (c : Nat),
      ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = c).card =
      (orderedPairs7List.map fun p => if T (f p.1) (f p.2) == c then 1 else 0).sum := by
    intro c
    rw [orderedPairs7_eq, Finset.card_eq_sum_ones, Finset.sum_filter,
        List.sum_toFinset _ orderedPairs7List_nodup]
    apply congrArg List.sum
    apply List.map_congr_left; intro p _
    by_cases h : T (f p.1) (f p.2) = c <;> simp [h]
  unfold degA7 degB7 baseQR5 degQR5
  rw [hcard 2, hcard 3]
  simp only [orderedPairs7List, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, zero_add, add_zero]
  have h56_2 : (if T (f 5) (f 6) == 2 then (1 : Nat) else 0) = (if T (f 5) (f 6) = 2 then 1 else 0) := by
    by_cases h : T (f 5) (f 6) = 2 <;> simp [h]
  have h56_3 : (if T (f 5) (f 6) == 3 then (1 : Nat) else 0) = (if T (f 5) (f 6) = 3 then 1 else 0) := by
    by_cases h : T (f 5) (f 6) = 3 <;> simp [h]
  constructor
  · rw [h56_2]; ac_rfl
  · rw [h56_3]; ac_rfl

/-- Exact equivalence between `sumL1 mode v0 v1` and the 56-bit Kronecker-packed `countEdge` sum! -/
theorem sumL1_eq_packed_countEdge (mode : Nat) (v0 v1 : Fin 2048) (h01 : modeT mode v0 v1 ≠ 0) :
    sumL1 mode v0 v1 =
      ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22,
        countEdge (modeT mode) v0 v1 a b * monomNat a b := by
  set T := modeT mode
  -- First express `sumL1` as a 5-fold sum over `Fin 2048` of a validity-guarded monomial, peeling 1 level at a time.
  have h5 : sumL1 mode v0 v1 =
      ∑ r1 : Fin 2048, ∑ r2 : Fin 2048, ∑ r3 : Fin 2048, ∑ u : Fin 2048, ∑ v : Fin 2048,
        if isValid7 T ![v0, v1, r1, r2, r3, u, v] then
          monomNat (degA7 T ![v0, v1, r1, r2, r3, u, v]) (degB7 T ![v0, v1, r1, r2, r3, u, v])
        else 0 := by
    unfold sumL1 maskSet2048 nb0Mask
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r1 _
    simp only [Nat.testBit_and, Bool.and_eq_true, testBit_modeMA, decide_eq_true_eq]
    split_ifs with hr1
    · unfold sumL2 maskSet2048 nb1Mask nb0Mask
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro r2 _
      simp only [Nat.testBit_and, Bool.and_eq_true, testBit_modeMA, decide_eq_true_eq]
      split_ifs with hr2
      · unfold sumL3 maskSet2048 nb2Mask nb1Mask nb0Mask
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro r3 _
        simp only [Nat.testBit_and, Bool.and_eq_true, testBit_modeMA, decide_eq_true_eq]
        split_ifs with hr3
        · unfold leafTarget nb3Mask nb2Mask nb1Mask nb0Mask
          dsimp only
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          simp only [Nat.testBit_and, Bool.and_eq_true, testBit_modeMA, decide_eq_true_eq]
          split_ifs with hu
          · rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro v _
            by_cases hv : ((((T v0 v ≠ 0 ∧ T v1 v ≠ 0) ∧ T r1 v ≠ 0) ∧ T r2 v ≠ 0) ∧ T r3 v ≠ 0)
            · rw [if_pos hv]
              by_cases huv : T u v = 0
              · have hnot : ¬ isValid7 T ![v0, v1, r1, r2, r3, u, v] := by
                  intro hval; exact hval (5, 6) (by decide) huv
                rw [if_pos huv, if_neg hnot]
              · have hval : isValid7 T ![v0, v1, r1, r2, r3, u, v] := by
                  intro p hp
                  rw [orderedPairs7_eq] at hp
                  simp only [orderedPairs7List, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | exact h01 | exact hr1.1 | exact hr1.2 | exact hr2.1.1 | exact hr2.1.2 | exact hr2.2 |
                          exact hr3.1.1.1 | exact hr3.1.1.2 | exact hr3.1.2 | exact hr3.2 |
                          exact hu.1.1.1.1 | exact hu.1.1.1.2 | exact hu.1.1.2 | exact hu.1.2 | exact hu.2 |
                          exact hv.1.1.1.1 | exact hv.1.1.1.2 | exact hv.1.1.2 | exact hv.1.2 | exact hv.2 | exact huv
                rw [if_neg huv, if_pos hval]
                have hdeg := degAB7_eq_leaf T ![v0, v1, r1, r2, r3, u, v]
                dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdeg
                rw [hdeg.1, hdeg.2]; rfl
            · rw [if_neg hv]; symm; rw [if_neg]
              intro hval; apply hv
              exact ⟨⟨⟨⟨hval (0,6) (by decide), hval (1,6) (by decide)⟩, hval (2,6) (by decide)⟩, hval (3,6) (by decide)⟩, hval (4,6) (by decide)⟩
          · symm; apply Finset.sum_eq_zero; intro v _; rw [if_neg]
            intro hval; apply hu
            exact ⟨⟨⟨⟨hval (0,5) (by decide), hval (1,5) (by decide)⟩, hval (2,5) (by decide)⟩, hval (3,5) (by decide)⟩, hval (4,5) (by decide)⟩
        · symm; apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _; rw [if_neg]
          intro hval; apply hr3
          exact ⟨⟨⟨hval (0,4) (by decide), hval (1,4) (by decide)⟩, hval (2,4) (by decide)⟩, hval (3,4) (by decide)⟩
      · symm; apply Finset.sum_eq_zero; intro r3 _; apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _; rw [if_neg]
        intro hval; apply hr2
        exact ⟨⟨hval (0,3) (by decide), hval (1,3) (by decide)⟩, hval (2,3) (by decide)⟩
    · symm; apply Finset.sum_eq_zero; intro r2 _; apply Finset.sum_eq_zero; intro r3 _; apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _; rw [if_neg]
      intro hval; apply hr1
      exact ⟨hval (0,2) (by decide), hval (1,2) (by decide)⟩
  rw [h5]
  -- Bijection between 5-tuples `(r1, r2, r3, u, v)` and `{f : Fin 7 → Fin 2048 | f 0 = v0 ∧ f 1 = v1}`!
  have hflat : (∑ r1 : Fin 2048, ∑ r2 : Fin 2048, ∑ r3 : Fin 2048, ∑ u : Fin 2048, ∑ v : Fin 2048,
        if isValid7 T ![v0, v1, r1, r2, r3, u, v] then
          monomNat (degA7 T ![v0, v1, r1, r2, r3, u, v]) (degB7 T ![v0, v1, r1, r2, r3, u, v])
        else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 2048 => f 0 = v0 ∧ f 1 = v1 ∧ isValid7 T f),
        monomNat (degA7 T f) (degB7 T f) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij (fun t : (((Fin 2048 × Fin 2048) × Fin 2048) × Fin 2048) × Fin 2048 =>
      ![v0, v1, t.1.1.1.1, t.1.1.1.2, t.1.1.2, t.1.2, t.2])
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨rfl, rfl, ht⟩
    · intro a _ b _ hab
      have h2 := congrFun hab 2; have h3 := congrFun hab 3; have h4 := congrFun hab 4
      have h5 := congrFun hab 5; have h6 := congrFun hab 6
      rcases a with ⟨⟨⟨⟨a2, a3⟩, a4⟩, a5⟩, a6⟩
      rcases b with ⟨⟨⟨⟨b2, b3⟩, b4⟩, b5⟩, b6⟩
      simp only [Matrix.cons_val] at h2 h3 h4 h5 h6
      subst h2; subst h3; subst h4; subst h5; subst h6; rfl
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have heq : ![v0, v1, f 2, f 3, f 4, f 5, f 6] = f := by
        funext i; fin_cases i <;> simp [hf.1, hf.2.1]
      refine ⟨((((f 2, f 3), f 4), f 5), f 6), ?_, heq⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, heq, hf.2.2]
    · intro _ _; rfl
  rw [hflat]
  -- Group by `(degA7 T f, degB7 T f) ∈ range 22 × range 22`!
  rw [← Finset.sum_product']
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin 7 → Fin 2048 => f 0 = v0 ∧ f 1 = v1 ∧ isValid7 T f),
      (degA7 T f, degB7 T f) ∈ Finset.range 22 ×ˢ Finset.range 22 := by
    intro f _; simp [degA7_lt22, degB7_lt22]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro ab _
  have hinner : ∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = v0 ∧ f 1 = v1 ∧ isValid7 T f).filter
      (fun f => (degA7 T f, degB7 T f) = ab), monomNat (degA7 T f) (degB7 T f) =
      ∑ _f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = v0 ∧ f 1 = v1 ∧ isValid7 T f).filter
      (fun f => (degA7 T f, degB7 T f) = ab), monomNat ab.1 ab.2 := by
    apply Finset.sum_congr rfl; intro f hf
    simp only [Finset.mem_filter] at hf
    have h := hf.2
    rw [Prod.ext_iff] at h; dsimp only at h; rw [h.1, h.2]
  rw [hinner, Finset.sum_const, smul_eq_mul]
  apply congrArg (· * monomNat ab.1 ab.2)
  unfold countEdge; apply congrArg Finset.card; ext f
  simp [Prod.ext_iff, and_assoc]

lemma countEdge_lt_2pow56 (T : Fin 2048 → Fin 2048 → Nat) (v0 v1 : Fin 2048) (a b : Nat) :
    countEdge T v0 v1 a b < 2 ^ 56 := by
  have hle : countEdge T v0 v1 a b ≤ (Finset.univ : Finset (Fin 5 → Fin 2048)).card := by
    unfold countEdge
    refine Finset.card_le_card_of_injOn (fun f (i : Fin 5) => f ⟨i.val + 2, by omega⟩)
      (fun _ _ => by simp) ?_
    intro f1 hf1 f2 hf2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    funext j; fin_cases j
    · exact hf1.1.trans hf2.1.symm
    · exact hf1.2.1.trans hf2.2.1.symm
    · exact congrFun heq 0
    · exact congrFun heq 1
    · exact congrFun heq 2
    · exact congrFun heq 3
    · exact congrFun heq 4
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  have hpow : 2048 ^ 5 < 2 ^ 56 := by norm_num
  omega

/-- Direct lane extraction: `sumL1 mode v0 v1 = target` gives EVERY `countEdge` directly via `lane 56`! -/
theorem countEdge_eq_lane (mode : Nat) (v0 v1 : Fin 2048) (h01 : modeT mode v0 v1 ≠ 0)
    (target : Nat) (hsum : sumL1 mode v0 v1 = target) :
    ∀ a < 22, ∀ b < 22, countEdge (modeT mode) v0 v1 a b = lane 56 (22 * a + b) target := by
  rw [sumL1_eq_packed_countEdge mode v0 v1 h01] at hsum
  let f : Nat → Nat := fun k => countEdge (modeT mode) v0 v1 (k / 22) (k % 22)
  have hf : ∀ k < 484, f k < 2 ^ 56 := fun k _ => countEdge_lt_2pow56 _ _ _ _ _
  have hpack : (∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, countEdge (modeT mode) v0 v1 a b * monomNat a b) =
      ∑ k ∈ Finset.range 484, f k * 2 ^ (56 * k) := by
    simp_rw [monomNat_eq_pow]
    let e : (Fin 22 × Fin 22) ≃ Fin 484 :=
      { toFun := fun p => ⟨22 * p.1.val + p.2.val, by omega⟩
        invFun := fun k => (⟨k.val / 22, by omega⟩, ⟨k.val % 22, by omega⟩)
        left_inv := fun p => by ext <;> dsimp <;> omega
        right_inv := fun k => by ext; dsimp; omega }
    rw [← Fin.sum_univ_eq_sum_range (n := 484), ← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro a _
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro b _
    have hd : (22 * a.val + b.val) / 22 = a.val := by omega
    have hm : (22 * a.val + b.val) % 22 = b.val := by omega
    simp [e, f, hd, hm]
  rw [hpack] at hsum
  have hl := (lane_of_sum 56 484 f hf).2
  intro a ha b hb
  have hk : 22 * a + b < 484 := by omega
  have h := hl (22 * a + b) hk
  rw [hsum] at h
  have hd : (22 * a + b) / 22 = a := by omega
  have hm : (22 * a + b) % 22 = b := by omega
  simpa [f, hd, hm] using h.symm

/-! ### Part 3: Vertex-Transitivity, Edge-Orbit Transitivity & Double-Counting -/

lemma vertex_transitive_aut2048 (u : Fin 2048) :
    ∃ g : Fin 2048 → Fin 2048, IsAut2048 g ∧ g 0 = u := by
  set x := base2048 u
  cases hpx : part10 x
  · have htr := isAut2048_transL x hpx
    have h0 : transL x 0 = mk2048 false x := by
      unfold transL; simp [base2048, layer2048, part10, part10N, betaK3, betaK3N, featAN, featBN, featCN, xor10]
    cases hla : layer2048 u
    · refine ⟨transL x, htr, ?_⟩; rw [h0, ← hla, mk2048_layer_base]
    · refine ⟨flipBit ∘ transL x, isAut2048_flipBit.comp htr, ?_⟩
      simp only [Function.comp_apply, h0, flipBit, layer2048_mk2048, base2048_mk2048, Bool.not_false]
      rw [← hla, mk2048_layer_base]
  · -- `part10 x = true`: compose `transL (xor10 x 256) ∘ permLR` (since `permLR 0 = mk2048 false 256`!)
    have hp0 : permLR 0 = mk2048 false 256 := by decide
    have hpt : part10 (xor10 x 256) = false := by
      rw [part10_xor, hpx]; rfl
    have htr := (isAut2048_transL (xor10 x 256) hpt).comp isAut2048_permLR
    have hbase : base2048 ((transL (xor10 x 256) ∘ permLR) 0) = x := by
      simp only [Function.comp_apply, hp0, transL, base2048_mk2048]
      rw [xor10_comm x 256, xor10_cancel_left]
    cases hla : (layer2048 ((transL (xor10 x 256) ∘ permLR) 0) == layer2048 u)
    · refine ⟨flipBit ∘ (transL (xor10 x 256) ∘ permLR), isAut2048_flipBit.comp htr, ?_⟩
      have hne : layer2048 ((transL (xor10 x 256) ∘ permLR) 0) ≠ layer2048 u := fun h => by
        rw [h, beq_self_eq_true] at hla; cases hla
      have hnot : (!layer2048 ((transL (xor10 x 256) ∘ permLR) 0)) = layer2048 u := by
        cases h1 : layer2048 ((transL (xor10 x 256) ∘ permLR) 0) <;> cases h2 : layer2048 u <;> simp_all
      change flipBit ((transL (xor10 x 256) ∘ permLR) 0) = u
      unfold flipBit; rw [hnot, hbase, mk2048_layer_base]
    · refine ⟨transL (xor10 x 256) ∘ permLR, htr, ?_⟩
      have heq : layer2048 ((transL (xor10 x 256) ∘ permLR) 0) = layer2048 u := beq_iff_eq.mp hla
      rw [← mk2048_layer_base ((transL (xor10 x 256) ∘ permLR) 0), heq, hbase, mk2048_layer_base]

lemma aut_preserves_isValid7 {T : Fin 2048 → Fin 2048 → Nat} {g : Fin 2048 → Fin 2048}
    (hg : ∀ u v, T (g u) (g v) = T u v) (f : Fin 7 → Fin 2048) :
    isValid7 T (g ∘ f) ↔ isValid7 T f := by
  unfold isValid7; simp only [Function.comp_apply, hg]

lemma aut_preserves_degA7 {T : Fin 2048 → Fin 2048 → Nat} {g : Fin 2048 → Fin 2048}
    (hg : ∀ u v, T (g u) (g v) = T u v) (f : Fin 7 → Fin 2048) :
    degA7 T (g ∘ f) = degA7 T f := by
  unfold degA7; simp only [Function.comp_apply, hg]

lemma aut_preserves_degB7 {T : Fin 2048 → Fin 2048 → Nat} {g : Fin 2048 → Fin 2048}
    (hg : ∀ u v, T (g u) (g v) = T u v) (f : Fin 7 → Fin 2048) :
    degB7 T (g ∘ f) = degB7 T f := by
  unfold degB7; simp only [Function.comp_apply, hg]

lemma countEdge_eq_of_aut {T : Fin 2048 → Fin 2048 → Nat} {g : Fin 2048 → Fin 2048}
    (hbij : Function.Bijective g) (hT : ∀ u v, T (g u) (g v) = T u v)
    (v0 v1 : Fin 2048) (a b : Nat) :
    countEdge T (g v0) (g v1) a b = countEdge T v0 v1 a b := by
  unfold countEdge
  symm
  refine Finset.card_bij (fun f _ => g ∘ f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨by simp [hf.1], by simp [hf.2.1], (aut_preserves_isValid7 hT f).mpr hf.2.2.1,
           by rw [aut_preserves_degA7 hT, hf.2.2.2.1], by rw [aut_preserves_degB7 hT, hf.2.2.2.2]⟩
  · intro f1 _ f2 _ heq; funext i; exact hbij.1 (congrFun heq i)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let e := Equiv.ofBijective g hbij
    have he : ∀ y, g (e.symm y) = y := fun y => e.apply_symm_apply y
    have hcomp : g ∘ (e.symm ∘ f) = f := by funext i; exact he (f i)
    refine ⟨e.symm ∘ f, ?_, hcomp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by apply hbij.1; change g (e.symm (f 0)) = g v0; rw [he, hf.1],
            by apply hbij.1; change g (e.symm (f 1)) = g v1; rw [he, hf.2.1],
            (aut_preserves_isValid7 hT _).mp (by rw [hcomp]; exact hf.2.2.1),
            by rw [← aut_preserves_degA7 hT, hcomp, hf.2.2.2.1],
            by rw [← aut_preserves_degB7 hT, hcomp, hf.2.2.2.2]⟩

/-- General 21-pair double-counting identity for any symmetric, vertex-transitive `T`! -/
lemma double_count_edges (T : Fin 2048 → Fin 2048 → Nat)
    (hTsym : ∀ u v, T u v = T v u)
    (htrans : ∀ u : Fin 2048, ∃ g : Fin 2048 → Fin 2048,
      Function.Bijective g ∧ (∀ x y, T (g x) (g y) = T x y) ∧ g 0 = u)
    (c : Nat) (hc : c = 2 ∨ c = 3) (a b : Nat) :
    (if c = 2 then a else b) * count0 T a b =
      21 * ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => T 0 v = c), countEdge T 0 v a b := by
  set S0 := Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = 0 ∧ isValid7 T f ∧ degA7 T f = a ∧ degB7 T f = b
  set Sall := Finset.univ.filter fun f : Fin 7 → Fin 2048 => isValid7 T f ∧ degA7 T f = a ∧ degB7 T f = b
  -- Step 1: `Sall.card = 2048 * S0.card` by vertex-transitivity!
  have hSall_eq : ∀ u : Fin 2048,
      (Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = u ∧ isValid7 T f ∧ degA7 T f = a ∧ degB7 T f = b).card =
      S0.card := by
    intro u
    obtain ⟨g, hbij, hT, hg0⟩ := htrans u
    symm
    refine Finset.card_bij (fun f _ => g ∘ f) ?_ ?_ ?_
    · intro f hf
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨by simp [hf.1, hg0], (aut_preserves_isValid7 hT f).mpr hf.2.1,
             by rw [aut_preserves_degA7 hT, hf.2.2.1], by rw [aut_preserves_degB7 hT, hf.2.2.2]⟩
    · intro f1 _ f2 _ heq; funext i; exact hbij.1 (congrFun heq i)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let e := Equiv.ofBijective g hbij
      have he : ∀ y, g (e.symm y) = y := fun y => e.apply_symm_apply y
      have hcomp : g ∘ (e.symm ∘ f) = f := by funext i; exact he (f i)
      refine ⟨e.symm ∘ f, ?_, hcomp⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by apply hbij.1; change g (e.symm (f 0)) = g 0; rw [he, hf.1, hg0],
              (aut_preserves_isValid7 hT _).mp (by rw [hcomp]; exact hf.2.1),
              by rw [← aut_preserves_degA7 hT, hcomp, hf.2.2.1],
              by rw [← aut_preserves_degB7 hT, hcomp, hf.2.2.2]⟩
  have hcard_all : Sall.card = 2048 * S0.card := by
    have hfib : Sall.card = ∑ u : Fin 2048, (Sall.filter fun f => f 0 = u).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun f => f 0) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.card_eq_sum_ones]
    rw [hfib]
    have hcongr : ∀ u : Fin 2048, (Sall.filter fun f => f 0 = u).card = S0.card := by
      intro u; rw [← hSall_eq u]; apply congrArg Finset.card; ext f; simp [Sall, and_comm]
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Step 2: Double-count pairs `(f, p) ∈ Sall × orderedPairs 7` with `T (f p.1) (f p.2) = c`!
  have hL : ∑ f ∈ Sall, ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = c).card =
      (if c = 2 then a else b) * Sall.card := by
    have hconst : ∀ f ∈ Sall, ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = c).card = (if c = 2 then a else b) := by
      intro f hf
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hc with rfl | rfl
      · simpa [degA7] using hf.2.1
      · simpa [degB7] using hf.2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ f ∈ Sall, ((orderedPairs 7).filter fun p => T (f p.1) (f p.2) = c).card =
      ∑ p ∈ orderedPairs 7, (Sall.filter fun f => T (f p.1) (f p.2) = c).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  -- Step 3: Every `p = (i, j) ∈ orderedPairs 7` has the same filtered card as `(0, 1)` via coordinate permutation!
  have hp_eq : ∀ p ∈ orderedPairs 7,
      (Sall.filter fun f => T (f p.1) (f p.2) = c).card =
      (Sall.filter fun f => T (f 0) (f 1) = c).card := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    -- Construct a permutation `σ : Equiv.Perm (Fin 7)` sending `0 ↦ p.1` and `1 ↦ p.2`!
    let σ1 : Equiv.Perm (Fin 7) := Equiv.swap 0 p.1
    let σ : Equiv.Perm (Fin 7) := Equiv.swap (σ1.symm p.2) 1 |>.trans σ1
    have hσ0 : σ 0 = p.1 := by
      dsimp [σ, σ1]
      have h0ne : (0 : Fin 7) ≠ (1 : Fin 7) := by decide
      have h0ne2 : (0 : Fin 7) ≠ Equiv.swap (0 : Fin 7) p.1 p.2 := by
        intro h; have := congrArg (Equiv.swap (0 : Fin 7) p.1) h
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
        exact hne this
      rw [Equiv.swap_apply_of_ne_of_ne h0ne2 h0ne, Equiv.swap_apply_left]
    have hσ1 : σ 1 = p.2 := by dsimp [σ, σ1]; simp
    have hperm_valid : ∀ f : Fin 7 → Fin 2048, isValid7 T (f ∘ σ) ↔ isValid7 T f := by
      have haux : ∀ (τ : Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 2048), isValid7 T f → isValid7 T (f ∘ τ) := by
        intro τ f hf q hq
        have hqne : τ q.1 ≠ τ q.2 := fun h => ne_of_lt (Finset.mem_filter.mp hq).2 (τ.injective h)
        rcases lt_or_gt_of_ne hqne with h1 | h2
        · exact hf (τ q.1, τ q.2) (by simp [orderedPairs, h1])
        · rw [hTsym]; exact hf (τ q.2, τ q.1) (by simp [orderedPairs, h2])
      intro f; exact ⟨fun h => by simpa [Function.comp_assoc] using haux σ.symm (f ∘ σ) h, haux σ f⟩
    have hperm_deg : ∀ (k : Nat) (f : Fin 7 → Fin 2048),
        ((orderedPairs 7).filter fun q => T (f (σ q.1)) (f (σ q.2)) = k).card =
        ((orderedPairs 7).filter fun q => T (f q.1) (f q.2) = k).card := by
      intro k f
      refine Finset.card_bij
        (fun q _ => if σ q.1 < σ q.2 then (σ q.1, σ q.2) else (σ q.2, σ q.1))
        ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hq ⊢
        have hqne : σ q.1 ≠ σ q.2 := fun h => ne_of_lt hq.1 (σ.injective h)
        split_ifs with h1
        · exact ⟨h1, hq.2⟩
        · exact ⟨lt_of_le_of_ne (not_lt.mp h1) hqne.symm, by rw [hTsym]; exact hq.2⟩
      · intro q1 hq1 q2 hq2 heq
        have h1 : q1.1 < q1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
        have h2 : q2.1 < q2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        split_ifs at heq with c1 c2 c2
        · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
        · have e1 := σ.injective (Prod.mk.inj heq).1; have e2 := σ.injective (Prod.mk.inj heq).2; omega
        · have e1 := σ.injective (Prod.mk.inj heq).1; have e2 := σ.injective (Prod.mk.inj heq).2; omega
        · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1)
      · intro r hr
        simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hr
        have hne' : σ.symm r.1 ≠ σ.symm r.2 := fun h => ne_of_lt hr.1 (σ.symm.injective h)
        rcases lt_or_gt_of_ne hne' with h1 | h2
        · refine ⟨(σ.symm r.1, σ.symm r.2), ?_, ?_⟩
          · simp [orderedPairs, h1, hr.2]
          · simp [hr.1]
        · refine ⟨(σ.symm r.2, σ.symm r.1), ?_, ?_⟩
          · simp [orderedPairs, h2, hTsym, hr.2]
          · simp [not_lt.mpr (le_of_lt hr.1)]
    refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
    · intro f hf
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨⟨(hperm_valid f).mpr hf.1.1,
              by unfold degA7; simpa [Function.comp_apply] using (hperm_deg 2 f).trans hf.1.2.1,
              by unfold degB7; simpa [Function.comp_apply] using (hperm_deg 3 f).trans hf.1.2.2⟩,
             by simp [hσ0, hσ1, hf.2]⟩
    · intro f1 _ f2 _ heq; funext i; simpa using congrFun heq (σ.symm i)
    · intro g hg
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hcomp : (g ∘ σ.symm) ∘ σ = g := by funext i; simp
      have hp1 : σ.symm p.1 = 0 := by rw [← hσ0, Equiv.symm_apply_apply]
      have hp2 : σ.symm p.2 = 1 := by rw [← hσ1, Equiv.symm_apply_apply]
      refine ⟨g ∘ σ.symm, ?_, hcomp⟩
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨(hperm_valid _).mp (by rw [hcomp]; exact hg.1.1),
               by unfold degA7; rw [← hperm_deg 2 (g ∘ σ.symm)]; simpa [Function.comp_apply, degA7] using hg.1.2.1,
               by unfold degB7; rw [← hperm_deg 3 (g ∘ σ.symm)]; simpa [Function.comp_apply, degB7] using hg.1.2.2⟩,
              by simpa [Function.comp_apply, hp1, hp2] using hg.2⟩
  -- Step 4: Express `(Sall.filter (T (f 0) (f 1) = c)).card = 2048 * ∑ v, countEdge T 0 v a b`!
  have h01_card : (Sall.filter fun f => T (f 0) (f 1) = c).card =
      2048 * ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => T 0 v = c), countEdge T 0 v a b := by
    have hfib : (Sall.filter fun f => T (f 0) (f 1) = c).card =
        ∑ u : Fin 2048, ((Sall.filter fun f => T (f 0) (f 1) = c).filter fun f => f 0 = u).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun f => f 0) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.card_eq_sum_ones]
    rw [hfib]
    have hu_eq : ∀ u : Fin 2048,
        ((Sall.filter fun f => T (f 0) (f 1) = c).filter fun f => f 0 = u).card =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => T 0 v = c), countEdge T 0 v a b := by
      intro u
      obtain ⟨g, hbij, hT, hg0⟩ := htrans u
      have hfib_v : ((Sall.filter fun f => T (f 0) (f 1) = c).filter fun f => f 0 = u).card =
          ∑ w ∈ Finset.univ.filter (fun w : Fin 2048 => T u w = c), countEdge T u w a b := by
        rw [Finset.card_eq_sum_ones]
        have hmaps : ∀ f ∈ (Sall.filter fun f => T (f 0) (f 1) = c).filter (fun f => f 0 = u),
            f 1 ∈ Finset.univ.filter (fun w : Fin 2048 => T u w = c) := by
          intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; rw [← hf.2]; exact hf.1.2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl; intro w hw
        rw [← Finset.card_eq_sum_ones]; unfold countEdge; apply congrArg Finset.card; ext f
        simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        constructor
        · rintro ⟨⟨⟨⟨hv, ha, hb⟩, _⟩, hf0⟩, hf1⟩; exact ⟨hf0, hf1, hv, ha, hb⟩
        · rintro ⟨hf0, hf1, hv, ha, hb⟩; exact ⟨⟨⟨⟨hv, ha, hb⟩, by rw [hf0, hf1]; exact hw⟩, hf0⟩, hf1⟩
      rw [hfib_v]
      symm
      apply Finset.sum_nbij g
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; rw [← hg0, hT, hv]
      · intro x _ y _ hxy; exact hbij.1 hxy
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨v, rfl⟩ := hbij.2 w
        exact ⟨v, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hg0, hT] at hw; exact hw, rfl⟩
      · intro v _; rw [← hg0, countEdge_eq_of_aut hbij hT]
    simp only [hu_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Combine Steps 1-4 and cancel `2048 ≠ 0`!
  have hall_eq : 2048 * ((if c = 2 then a else b) * count0 T a b) =
      2048 * (21 * ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => T 0 v = c), countEdge T 0 v a b) := by
    calc 2048 * ((if c = 2 then a else b) * count0 T a b)
        = (if c = 2 then a else b) * (2048 * S0.card) := by unfold count0; ring
      _ = (if c = 2 then a else b) * Sall.card := by rw [hcard_all]
      _ = ∑ p ∈ orderedPairs 7, (Sall.filter fun f => T (f p.1) (f p.2) = c).card := by rw [← hL, hswap]
      _ = ∑ _p ∈ orderedPairs 7, (Sall.filter fun f => T (f 0) (f 1) = c).card := Finset.sum_congr rfl hp_eq
      _ = 21 * (Sall.filter fun f => T (f 0) (f 1) = c).card := by
            rw [Finset.sum_const, card_orderedPairs7, smul_eq_mul]
      _ = 2048 * (21 * ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => T 0 v = c), countEdge T 0 v a b) := by
            rw [h01_card]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2048) hall_eq

/-! ### Part 4: Explicit Orbit-Transitivity Witnesses (`F32`, `W6`, `W7`) -/

private def f32Words : List (Fin 2048 × List Nat) :=
  [(256, []), (271, [11, 10]), (307, [1, 11, 10]), (316, [11, 1, 11]),
   (451, [13, 6, 9, 10]), (460, [12, 1, 11]), (496, [12, 11]), (511, [12, 10]),
   (597, [9, 10]), (598, [13]), (601, [0, 13]), (602, [9, 11]),
   (613, [5, 9, 10]), (614, [5, 13]), (617, [8, 13]), (618, [8, 9, 10]),
   (661, [6, 9, 10]), (662, [6, 13]), (665, [6, 0, 13]), (666, [6, 9, 11]),
   (677, [6, 5, 9, 10]), (678, [13, 12, 11]), (681, [13, 12, 10]), (682, [9, 12]),
   (768, [10]), (783, [11]), (819, [1, 11]), (828, [0, 1, 11]),
   (963, [2, 1, 11]), (972, [12, 1, 11, 10]), (1008, [12, 11, 10]), (1023, [12])]

private lemma isAut2048_applyWordFin (w : List Nat) : IsAut2048 (applyWordFin baseAut2048 w) := by
  induction w with
  | nil => exact IsAut2048.id
  | cons idx rest ih =>
    have heq : applyWordFin baseAut2048 (idx :: rest) = baseAut2048 idx ∘ applyWordFin baseAut2048 rest := rfl
    rw [heq]; exact (isAut2048_baseAut idx).comp ih

private lemma f32_orbit_witness (v : Fin 2048) (hv : edgeTypeRed 0 v = 2) :
    ∃ g : Fin 2048 → Fin 2048, IsAut2048 g ∧ g 0 = 0 ∧ g 256 = v := by
  have hall : ∀ u : Fin 2048,
      (edgeTypeRed 0 u != 2 || f32Words.any (fun p => p.1 == u)) = true :=
    forall_fin2048 (fun u => edgeTypeRed 0 u != 2 || f32Words.any (fun p => p.1 == u)) (by decide)
  have hmem : ∃ w, (v, w) ∈ f32Words := by
    have h := hall v; simp [hv, List.any_eq_true] at h; exact h
  obtain ⟨w, hpw⟩ := hmem
  have hok : f32Words.all (fun p =>
      applyWordFin baseAut2048 p.2 0 == 0 && applyWordFin baseAut2048 p.2 256 == p.1) = true := by decide
  rw [List.all_eq_true] at hok
  have h := hok (v, w) hpw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨applyWordFin baseAut2048 w, isAut2048_applyWordFin w, h.1, h.2⟩

private lemma card_f32_red : (Finset.univ.filter fun v : Fin 2048 => edgeTypeRed 0 v = 2).card = 32 := by
  have h : (Finset.univ.filter fun v : Fin 2048 => edgeTypeRed 0 v = 2) =
           (Finset.univ.filter fun v : Fin 2048 => (rm2 0).testBit v.val = true) := by
    ext v; simp [testBit_rm2]
  rw [h, ← pop2048_eq]; decide

private lemma card_f32_blue : (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlue 0 v = 2).card = 32 := by
  have h : (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlue 0 v = 2) =
           (Finset.univ.filter fun v : Fin 2048 => (bm2 0).testBit v.val = true) := by
    ext v; simp [testBit_bm2]
  rw [h, ← pop2048_eq]; decide

private def w6Words : List (Fin 2048 × List Nat) :=
  [(1039, []), (1075, [1]), (1084, [0, 1]), (1219, [2, 1]), (1228, [2, 0, 1]), (1264, [1, 2, 0, 1])]

private lemma w6_orbit_witness (v : Fin 2048) (hv : edgeTypeRed 0 v = 3) (hne : v ≠ 1279) :
    ∃ g : Fin 2048 → Fin 2048, IsAut2048 g ∧ g 0 = 0 ∧ g 1039 = v := by
  have hall : ∀ u : Fin 2048,
      (edgeTypeRed 0 u != 3 || (u == 1279) || w6Words.any (fun p => p.1 == u)) = true :=
    forall_fin2048 (fun u => edgeTypeRed 0 u != 3 || (u == 1279) || w6Words.any (fun p => p.1 == u)) (by decide)
  have hmem : ∃ w, (v, w) ∈ w6Words := by
    have h := hall v; simp [hv, hne, List.any_eq_true] at h; exact h
  obtain ⟨w, hpw⟩ := hmem
  have hok : w6Words.all (fun p =>
      applyWordFin baseAut2048 p.2 0 == 0 && applyWordFin baseAut2048 p.2 1039 == p.1) = true := by decide
  rw [List.all_eq_true] at hok
  have h := hok (v, w) hpw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨applyWordFin baseAut2048 w, isAut2048_applyWordFin w, h.1, h.2⟩

/-- Explicit `O^-(10,2)` 2-reflection product `r_7 ∘ r_247` preserving `W` and mapping `1039 ↦ 1279`! -/
private def map1039To1279 (u : Fin 2048) : Fin 2048 :=
  mk2048 (layer2048 u) (refl10 7 (refl10 247 (base2048 u)))

private lemma isAutRedW_map1039To1279 : IsAutRedW map1039To1279 := by
  let L : Fin 1024 → Fin 1024 := fun x => refl10 7 (refl10 247 x)
  have hlin : ∀ x y, L (xor10 x y) = xor10 (L x) (L y) := fun x y => by
    dsimp [L]; rw [refl10_linear, refl10_linear]
  have hbij : Function.Bijective L := (refl10_bij 7).comp (refl10_bij 247)
  have hQ : ∀ z, Q10 (L z) = Q10 z := fun z => by
    dsimp [L]; rw [refl10_Q10 7 (by decide), refl10_Q10 247 (by decide)]
  have hW : ∀ z, inW (L z) = inW z := fun z =>
    beq_iff_eq.mp (forall_fin1024 (fun i => inW (L i) == inW i) (by decide) z)
  have hbij2 : Function.Bijective map1039To1279 := by
    have heq : map1039To1279 = liftLinear L 0 := funext fun u => by simp [map1039To1279, liftLinear, L]
    rw [heq]; exact liftLinear_bij L hbij 0
  refine ⟨hbij2, fun u v => ?_⟩
  unfold edgeTypeRedNoF edgeTypeRed map1039To1279
  simp only [layer2048_mk2048, base2048_mk2048]
  change (if (if inF (xor10 (L (base2048 u)) (L (base2048 v))) then _ else _) == 2 then 0 else _) = _
  rw [← hlin, hQ, hW]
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

private lemma map1039To1279_0 : map1039To1279 0 = 0 := by decide
private lemma map1039To1279_1039 : map1039To1279 1039 = 1279 := by decide

lemma mul_count0_red_F (a b : Nat) :
    a * count0 edgeTypeRed a b = 672 * countEdge edgeTypeRed 0 256 a b := by
  have h := double_count_edges edgeTypeRed edgeTypeRed_symm
    (fun u => by obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u; exact ⟨g, hg.1, hg.2, h0⟩)
    2 (Or.inl rfl) a b
  simp only [↓reduceIte] at h
  have hcongr : ∀ v ∈ Finset.univ.filter (fun v : Fin 2048 => edgeTypeRed 0 v = 2),
      countEdge edgeTypeRed 0 v a b = countEdge edgeTypeRed 0 256 a b := by
    intro v hv
    obtain ⟨g, hg, hg0, hgv⟩ := f32_orbit_witness v (Finset.mem_filter.mp hv).2
    conv_lhs => rw [← hg0, ← hgv]
    exact countEdge_eq_of_aut hg.1 hg.2 0 256 a b
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_f32_red, smul_eq_mul] at h
  omega

lemma mul_count0_blue_F (a b : Nat) :
    a * count0 edgeTypeBlue a b = 672 * countEdge edgeTypeBlue 0 256 a b := by
  have h := double_count_edges edgeTypeBlue edgeTypeBlue_symm
    (fun u => by obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u; exact ⟨g, hg.1, hg.preserves_blue, h0⟩)
    2 (Or.inl rfl) a b
  simp only [↓reduceIte] at h
  have hcongr : ∀ v ∈ Finset.univ.filter (fun v : Fin 2048 => edgeTypeBlue 0 v = 2),
      countEdge edgeTypeBlue 0 v a b = countEdge edgeTypeBlue 0 256 a b := by
    intro v hv
    have hv_red : edgeTypeRed 0 v = 2 := by
      have htb := (Finset.mem_filter.mp hv).2
      unfold edgeTypeBlue at htb
      have hlt := edgeTypeRed_lt4 0 v
      match h : edgeTypeRed 0 v with | 0 => simp [h] at htb | 1 => simp [h] at htb | 2 => rfl | 3 => simp [h] at htb | _ + 4 => omega
    obtain ⟨g, hg, hg0, hgv⟩ := f32_orbit_witness v hv_red
    conv_lhs => rw [← hg0, ← hgv]
    exact countEdge_eq_of_aut hg.1 hg.preserves_blue 0 256 a b
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_f32_blue, smul_eq_mul] at h
  omega

private lemma count0_red_a0_eq_noF (b : Nat) :
    count0 edgeTypeRed 0 b = count0 edgeTypeRedNoF 0 b := by
  unfold count0; apply congrArg Finset.card; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hno2 : ∀ (f : Fin 7 → Fin 2048), (∀ p ∈ orderedPairs 7, edgeTypeRed (f p.1) (f p.2) ≠ 2) →
      (isValid7 edgeTypeRed f ↔ isValid7 edgeTypeRedNoF f) ∧
      degB7 edgeTypeRed f = degB7 edgeTypeRedNoF f := by
    intro f h2
    have heq : ∀ p ∈ orderedPairs 7, edgeTypeRedNoF (f p.1) (f p.2) = edgeTypeRed (f p.1) (f p.2) := by
      intro p hp; unfold edgeTypeRedNoF; simp [beq_false_of_ne (h2 p hp)]
    refine ⟨⟨fun hv p hp => by rw [heq p hp]; exact hv p hp, fun hv p hp => by rw [← heq p hp]; exact hv p hp⟩, ?_⟩
    unfold degB7; congr 1; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, h⟩ => ⟨hp, by rw [heq p hp]; exact h⟩, fun ⟨hp, h⟩ => ⟨hp, by rw [← heq p hp]; exact h⟩⟩
  constructor
  · rintro ⟨hf0, hv, ha, hb⟩
    have h2 : ∀ p ∈ orderedPairs 7, edgeTypeRed (f p.1) (f p.2) ≠ 2 := by
      intro p hp heq; unfold degA7 at ha
      have hpos : 0 < ((orderedPairs 7).filter fun q => edgeTypeRed (f q.1) (f q.2) = 2).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩⟩
      omega
    obtain ⟨hv', hb'⟩ := hno2 f h2
    have ha' : degA7 edgeTypeRedNoF f = 0 := by
      unfold degA7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; unfold edgeTypeRedNoF; split_ifs <;> simp_all
    exact ⟨hf0, hv'.mp hv, ha', by rw [← hb']; exact hb⟩
  · rintro ⟨hf0, hv, _, hb⟩
    have h2 : ∀ p ∈ orderedPairs 7, edgeTypeRed (f p.1) (f p.2) ≠ 2 := by
      intro p hp heq; have := hv p hp; unfold edgeTypeRedNoF at this; simp [heq] at this
    obtain ⟨hv', hb'⟩ := hno2 f h2
    have ha : degA7 edgeTypeRed f = 0 := by
      unfold degA7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h2
    exact ⟨hf0, hv'.mpr hv, ha, by rw [hb']; exact hb⟩

private lemma count0_blue_a0_eq_noF (b : Nat) :
    count0 edgeTypeBlue 0 b = count0 edgeTypeBlueNoF 0 b := by
  unfold count0; apply congrArg Finset.card; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hno2 : ∀ (f : Fin 7 → Fin 2048), (∀ p ∈ orderedPairs 7, edgeTypeBlue (f p.1) (f p.2) ≠ 2) →
      (isValid7 edgeTypeBlue f ↔ isValid7 edgeTypeBlueNoF f) ∧
      degB7 edgeTypeBlue f = degB7 edgeTypeBlueNoF f := by
    intro f h2
    have heq : ∀ p ∈ orderedPairs 7, edgeTypeBlueNoF (f p.1) (f p.2) = edgeTypeBlue (f p.1) (f p.2) := by
      intro p hp; unfold edgeTypeBlueNoF; simp [beq_false_of_ne (h2 p hp)]
    refine ⟨⟨fun hv p hp => by rw [heq p hp]; exact hv p hp, fun hv p hp => by rw [← heq p hp]; exact hv p hp⟩, ?_⟩
    unfold degB7; congr 1; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, h⟩ => ⟨hp, by rw [heq p hp]; exact h⟩, fun ⟨hp, h⟩ => ⟨hp, by rw [← heq p hp]; exact h⟩⟩
  constructor
  · rintro ⟨hf0, hv, ha, hb⟩
    have h2 : ∀ p ∈ orderedPairs 7, edgeTypeBlue (f p.1) (f p.2) ≠ 2 := by
      intro p hp heq; unfold degA7 at ha
      have hpos : 0 < ((orderedPairs 7).filter fun q => edgeTypeBlue (f q.1) (f q.2) = 2).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩⟩
      omega
    obtain ⟨hv', hb'⟩ := hno2 f h2
    have ha' : degA7 edgeTypeBlueNoF f = 0 := by
      unfold degA7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; unfold edgeTypeBlueNoF; split_ifs <;> simp_all
    exact ⟨hf0, hv'.mp hv, ha', by rw [← hb']; exact hb⟩
  · rintro ⟨hf0, hv, _, hb⟩
    have h2 : ∀ p ∈ orderedPairs 7, edgeTypeBlue (f p.1) (f p.2) ≠ 2 := by
      intro p hp heq; have := hv p hp; unfold edgeTypeBlueNoF at this; simp [heq] at this
    obtain ⟨hv', hb'⟩ := hno2 f h2
    have ha : degA7 edgeTypeBlue f = 0 := by
      unfold degA7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h2
    exact ⟨hf0, hv'.mpr hv, ha, by rw [hb']; exact hb⟩

private lemma card_w7_redNoF : (Finset.univ.filter fun v : Fin 2048 => edgeTypeRedNoF 0 v = 3).card = 7 := by
  have h : (Finset.univ.filter fun v : Fin 2048 => edgeTypeRedNoF 0 v = 3) =
           (Finset.univ.filter fun v : Fin 2048 => (rm3 0).testBit v.val = true) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_rm3, decide_eq_true_eq]
    unfold edgeTypeRedNoF; split_ifs with h2
    · simp only [beq_iff_eq] at h2
      exact ⟨fun h => absurd h (by decide), fun h => by rw [h] at h2; cases h2⟩
    · exact Iff.rfl
  rw [h, ← pop2048_eq]; decide

private lemma w7_blueNoF_eq :
    (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3) =
    insert (1279 : Fin 2048) ((Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3).erase 1279) := by
  ext v; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v = 1279
  · subst hv; simp; decide
  · simp [hv]

private lemma card_w6_blueNoF :
    ((Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3).erase 1279).card = 6 := by
  have h7 : (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3).card = 7 := by
    have h : (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3) =
             (Finset.univ.filter fun v : Fin 2048 => (rm3 0).testBit v.val = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_rm3, decide_eq_true_eq]
      unfold edgeTypeBlueNoF edgeTypeBlue
      have hlt := edgeTypeRed_lt4 0 v
      match hr : edgeTypeRed 0 v with
      | 0 => simp | 1 => simp | 2 => simp | 3 => simp | _ + 4 => omega
    rw [h, ← pop2048_eq]; decide
  have hmem : (1279 : Fin 2048) ∈ Finset.univ.filter (fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide
  rw [Finset.card_erase_of_mem hmem, h7]

lemma mul_count0_red_W (b : Nat) :
    b * count0 edgeTypeRed 0 b = 147 * countEdge edgeTypeRedNoF 0 1039 0 b := by
  rw [count0_red_a0_eq_noF]
  have h := double_count_edges edgeTypeRedNoF edgeTypeRedNoF_symm
    (fun u => by obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u; exact ⟨g, hg.1, hg.toRedW.2, h0⟩)
    3 (Or.inr rfl) 0 b
  simp only [show ¬(3 = 2) by decide, ↓reduceIte] at h
  have hcongr : ∀ v ∈ Finset.univ.filter (fun v : Fin 2048 => edgeTypeRedNoF 0 v = 3),
      countEdge edgeTypeRedNoF 0 v 0 b = countEdge edgeTypeRedNoF 0 1039 0 b := by
    intro v hv
    have hvr : edgeTypeRed 0 v = 3 := by
      have h3 := (Finset.mem_filter.mp hv).2; unfold edgeTypeRedNoF at h3
      split_ifs at h3
      exact h3
    by_cases h1279 : v = 1279
    · subst h1279
      conv_lhs => rw [← map1039To1279_0, ← map1039To1279_1039]
      exact countEdge_eq_of_aut isAutRedW_map1039To1279.1 isAutRedW_map1039To1279.2 0 1039 0 b
    · obtain ⟨g, hg, hg0, hgv⟩ := w6_orbit_witness v hvr h1279
      conv_lhs => rw [← hg0, ← hgv]
      exact countEdge_eq_of_aut hg.1 hg.toRedW.2 0 1039 0 b
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_w7_redNoF, smul_eq_mul] at h
  omega

lemma mul_count0_blue_W (b : Nat) :
    b * count0 edgeTypeBlue 0 b =
      21 * (6 * countEdge edgeTypeBlueNoF 0 1039 0 b + countEdge edgeTypeBlueNoF 0 1279 0 b) := by
  rw [count0_blue_a0_eq_noF]
  have h := double_count_edges edgeTypeBlueNoF edgeTypeBlueNoF_symm
    (fun u => by
      obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u
      exact ⟨g, hg.1, (hg.toModeAut 1).2, h0⟩)
    3 (Or.inr rfl) 0 b
  simp only [show ¬(3 = 2) by decide, ↓reduceIte] at h
  rw [w7_blueNoF_eq, Finset.sum_insert (Finset.notMem_erase 1279 _)] at h
  have hcongr : ∀ v ∈ (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3).erase 1279,
      countEdge edgeTypeBlueNoF 0 v 0 b = countEdge edgeTypeBlueNoF 0 1039 0 b := by
    intro v hv
    obtain ⟨hne, hv3⟩ := Finset.mem_erase.mp hv
    have hvr : edgeTypeRed 0 v = 3 := by
      have h3 := (Finset.mem_filter.mp hv3).2; unfold edgeTypeBlueNoF edgeTypeBlue at h3
      have hlt := edgeTypeRed_lt4 0 v
      match hr : edgeTypeRed 0 v with
      | 0 => simp [hr] at h3 | 1 => simp [hr] at h3 | 2 => simp [hr] at h3 | 3 => rfl | _ + 4 => omega
    obtain ⟨g, hg, hg0, hgv⟩ := w6_orbit_witness v hvr hne
    have hblueNoF : ∀ x y, edgeTypeBlueNoF (g x) (g y) = edgeTypeBlueNoF x y := (hg.toModeAut 1).2
    conv_lhs => rw [← hg0, ← hgv]
    exact countEdge_eq_of_aut hg.1 hblueNoF 0 1039 0 b
  have hsum : ∑ v ∈ (Finset.univ.filter fun v : Fin 2048 => edgeTypeBlueNoF 0 v = 3).erase 1279,
      countEdge edgeTypeBlueNoF 0 v 0 b = 6 * countEdge edgeTypeBlueNoF 0 1039 0 b := by
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_w6_blueNoF, smul_eq_mul]
  rw [hsum] at h
  omega

/-! ### Part 5: 64-to-1 Layer Projection onto `O^-(10,2)` (`CertO10`) -/

private lemma o10Sum5_eq_card (adj : Fin 1024 → Nat) :
    o10Sum adj 5 (mask1024 &&& adj 0) =
      (Finset.univ.filter fun f : Fin 7 → Fin 1024 =>
        f 0 = 0 ∧ ∀ p ∈ orderedPairs 7, (adj (f p.1)).testBit (f p.2).val = true).card := by
  have hbit0 : ∀ x : Fin 1024, (mask1024 &&& adj 0).testBit x.val = (adj 0).testBit x.val := fun x => by
    rw [Nat.testBit_and, testBit_mask1024, Bool.true_and]
  have h5 : o10Sum adj 5 (mask1024 &&& adj 0) =
      ∑ x1 : Fin 1024, ∑ x2 : Fin 1024, ∑ x3 : Fin 1024, ∑ x4 : Fin 1024, ∑ x5 : Fin 1024, ∑ x6 : Fin 1024,
        if ∀ p ∈ orderedPairs 7, (adj (![0, x1, x2, x3, x4, x5, x6] p.1)).testBit (![0, x1, x2, x3, x4, x5, x6] p.2).val = true
        then 1 else 0 := by
    have hstep : ∀ (d : Nat) (m : Nat), o10Sum adj (d + 1) m =
        ∑ x : Fin 1024, if m.testBit x.val = true then o10Sum adj d (m &&& adj x) else 0 := fun d m => by
      conv_lhs => unfold o10Sum maskSet1024
      rw [Finset.sum_filter]
    have hstep0 : ∀ (m : Nat), o10Sum adj 0 m =
        ∑ x : Fin 1024, if m.testBit x.val = true then 1 else 0 := fun m => by
      unfold o10Sum; rw [pop1024_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hstep 4]; apply Finset.sum_congr rfl; intro x1 _
    rw [hbit0]; split_ifs with h1
    · rw [hstep 3]; apply Finset.sum_congr rfl; intro x2 _
      simp only [Nat.testBit_and, Bool.and_eq_true, hbit0]
      split_ifs with h2
      · rw [hstep 2]; apply Finset.sum_congr rfl; intro x3 _
        simp only [Nat.testBit_and, Bool.and_eq_true, hbit0]
        split_ifs with h3
        · rw [hstep 1]; apply Finset.sum_congr rfl; intro x4 _
          simp only [Nat.testBit_and, Bool.and_eq_true, hbit0]
          split_ifs with h4
          · rw [hstep 0]; apply Finset.sum_congr rfl; intro x5 _
            simp only [Nat.testBit_and, Bool.and_eq_true, hbit0]
            split_ifs with h5
            · rw [hstep0]; apply Finset.sum_congr rfl; intro x6 _
              simp only [Nat.testBit_and, Bool.and_eq_true, hbit0]
              by_cases h6 : ((((((adj 0).testBit x6.val = true ∧ (adj x1).testBit x6.val = true) ∧
                  (adj x2).testBit x6.val = true) ∧ (adj x3).testBit x6.val = true) ∧
                  (adj x4).testBit x6.val = true) ∧ (adj x5).testBit x6.val = true)
              · rw [if_pos h6, if_pos]; intro p hp
                rw [orderedPairs7_eq] at hp
                simp only [orderedPairs7List, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | exact h1 | exact h2.1 | exact h2.2 | exact h3.1.1 | exact h3.1.2 | exact h3.2 |
                        exact h4.1.1.1 | exact h4.1.1.2 | exact h4.1.2 | exact h4.2 |
                        exact h5.1.1.1.1 | exact h5.1.1.1.2 | exact h5.1.1.2 | exact h5.1.2 | exact h5.2 |
                        exact h6.1.1.1.1.1 | exact h6.1.1.1.1.2 | exact h6.1.1.1.2 | exact h6.1.1.2 | exact h6.1.2 | exact h6.2
              · rw [if_neg h6, if_neg]; intro hall; apply h6
                exact ⟨⟨⟨⟨⟨hall (0,6) (by decide), hall (1,6) (by decide)⟩, hall (2,6) (by decide)⟩,
                  hall (3,6) (by decide)⟩, hall (4,6) (by decide)⟩, hall (5,6) (by decide)⟩
            · symm; apply Finset.sum_eq_zero; intro x6 _; rw [if_neg]; intro hall; apply h5
              exact ⟨⟨⟨⟨hall (0,5) (by decide), hall (1,5) (by decide)⟩, hall (2,5) (by decide)⟩,
                hall (3,5) (by decide)⟩, hall (4,5) (by decide)⟩
          · symm; apply Finset.sum_eq_zero; intro x5 _; apply Finset.sum_eq_zero; intro x6 _; rw [if_neg]; intro hall; apply h4
            exact ⟨⟨⟨hall (0,4) (by decide), hall (1,4) (by decide)⟩, hall (2,4) (by decide)⟩, hall (3,4) (by decide)⟩
        · symm; apply Finset.sum_eq_zero; intro x4 _; apply Finset.sum_eq_zero; intro x5 _; apply Finset.sum_eq_zero; intro x6 _; rw [if_neg]; intro hall; apply h3
          exact ⟨⟨hall (0,3) (by decide), hall (1,3) (by decide)⟩, hall (2,3) (by decide)⟩
      · symm; apply Finset.sum_eq_zero; intro x3 _; apply Finset.sum_eq_zero; intro x4 _; apply Finset.sum_eq_zero; intro x5 _; apply Finset.sum_eq_zero; intro x6 _; rw [if_neg]; intro hall; apply h2
        exact ⟨hall (0,2) (by decide), hall (1,2) (by decide)⟩
    · symm; apply Finset.sum_eq_zero; intro x2 _; apply Finset.sum_eq_zero; intro x3 _; apply Finset.sum_eq_zero; intro x4 _; apply Finset.sum_eq_zero; intro x5 _; apply Finset.sum_eq_zero; intro x6 _; rw [if_neg]; intro hall; apply h1
      exact hall (0,1) (by decide)
  rw [h5, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_filter,
      ← Finset.card_eq_sum_ones]
  refine Finset.card_bij
    (fun t _ => ![0, t.1.1.1.1.1, t.1.1.1.1.2, t.1.1.1.2, t.1.1.2, t.1.2, t.2]) ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ⟨rfl, ht⟩
  · intro a _ b _ hab
    have h1 := congrFun hab 1; have h2 := congrFun hab 2; have h3 := congrFun hab 3
    have h4 := congrFun hab 4; have h5 := congrFun hab 5; have h6 := congrFun hab 6
    rcases a with ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
    rcases b with ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩
    simp only [Matrix.cons_val] at h1 h2 h3 h4 h5 h6
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have heq : ![0, f 1, f 2, f 3, f 4, f 5, f 6] = f := by funext i; fin_cases i <;> simp [hf.1]
    exact ⟨(((((f 1, f 2), f 3), f 4), f 5), f 6),
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]; exact hf.2, heq⟩

private lemma redNoF_iff_blueMask (u v : Fin 2048) :
    edgeTypeRedNoF u v ≠ 0 ↔ (blueMask (base2048 u)).testBit (base2048 v).val = true := by
  rw [testBit_blueMask]
  unfold edgeTypeRedNoF edgeTypeRed
  dsimp only
  have haux : ∀ bF bW bQ bD bO : Bool, (bF = true → bQ = true) → (bW = true → bQ = false) →
      ((if (if bF = true then (if (bD == bO) = true then 2 else 0)
            else if bW = true then (if bD = true then 3 else 1)
            else if (!bQ) = true then 1 else 0) == 2 then 0
        else if bF = true then (if (bD == bO) = true then 2 else 0)
            else if bW = true then (if bD = true then 3 else 1)
            else if (!bQ) = true then 1 else 0) ≠ 0 ↔ ((!bQ) = true)) := by
    intro bF bW bQ bD bO h1 h2
    cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all
  exact haux _ _ _ _ _ (inF_imp_Q10 _) (inW_imp_not_Q10 _)

private lemma blueNoW_iff_redAllMask (u v : Fin 2048) :
    (edgeTypeBlue u v ≠ 0 ∧ edgeTypeBlue u v ≠ 3) ↔ (redAllMask (base2048 u)).testBit (base2048 v).val = true := by
  rw [testBit_redAllMask]
  unfold edgeTypeBlue edgeTypeRed
  dsimp only
  have haux : ∀ bF bW bQ bD bO : Bool, (bF = true → bQ = true) → (bW = true → bQ = false) →
      let r := if bF = true then (if (bD == bO) = true then 2 else 0)
               else if bW = true then (if bD = true then 3 else 1)
               else if (!bQ) = true then 1 else 0
      let b := match r with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
      ((b ≠ 0 ∧ b ≠ 3) ↔ (bQ = true)) := by
    intro bF bW bQ bD bO h1 h2
    cases bF <;> cases bW <;> cases bQ <;> cases bD <;> cases bO <;> simp_all
  exact haux _ _ _ _ _ (inF_imp_Q10 _) (inW_imp_not_Q10 _)

private lemma lift64_card (adj : Fin 1024 → Nat) (P : Fin 2048 → Fin 2048 → Prop) [DecidableRel P]
    (hP : ∀ u v : Fin 2048, P u v ↔ (adj (base2048 u)).testBit (base2048 v).val = true) :
    (Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = 0 ∧ ∀ p ∈ orderedPairs 7, P (f p.1) (f p.2)).card =
      64 * (Finset.univ.filter fun g : Fin 7 → Fin 1024 =>
        g 0 = 0 ∧ ∀ p ∈ orderedPairs 7, (adj (g p.1)).testBit (g p.2).val = true).card := by
  have heq : (Finset.univ.filter fun f : Fin 7 → Fin 2048 => f 0 = 0 ∧ ∀ p ∈ orderedPairs 7, P (f p.1) (f p.2)).card =
      ((Finset.univ : Finset (Fin 6 → Bool)) ×ˢ
       (Finset.univ.filter fun g : Fin 7 → Fin 1024 =>
          g 0 = 0 ∧ ∀ p ∈ orderedPairs 7, (adj (g p.1)).testBit (g p.2).val = true)).card := by
    refine Finset.card_bij
      (fun f _ => (fun i : Fin 6 => layer2048 (f ⟨i.val + 1, by omega⟩), fun i => base2048 (f i))) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hf ⊢
      exact ⟨by rw [hf.1]; rfl, fun p hp => (hP (f p.1) (f p.2)).mp (hf.2 p hp)⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      have hl := congrArg Prod.fst heq
      have hb := congrArg Prod.snd heq
      funext i
      rw [← mk2048_layer_base (f1 i), ← mk2048_layer_base (f2 i)]
      congr 1
      · by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0; subst hi; rw [hf1.1, hf2.1]
        · have h := congrFun hl ⟨i.val - 1, by omega⟩
          have hi : (⟨(⟨i.val - 1, by omega⟩ : Fin 6).val + 1, by omega⟩ : Fin 7) = i := Fin.ext (by dsimp; omega)
          simpa [hi] using h
      · exact congrFun hb i
    · intro p hp
      rcases p with ⟨lays, g⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      let f : Fin 7 → Fin 2048 := fun i =>
        if h : i.val = 0 then 0 else mk2048 (lays ⟨i.val - 1, by omega⟩) (g i)
      have hfbase : ∀ i : Fin 7, base2048 (f i) = g i := fun i => by
        dsimp [f]; split_ifs with h
        · have hi : i = 0 := Fin.ext h; subst hi; rw [hp.1]; rfl
        · rw [base2048_mk2048]
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp [f], fun q hq => (hP _ _).mpr (by rw [hfbase, hfbase]; exact hp.2 q hq)⟩
      · apply Prod.ext
        · funext i; dsimp [f]; rw [layer2048_mk2048]
        · funext i; exact hfbase i
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

theorem sum_count0_red_a0 :
    ∑ b ∈ Finset.range 22, count0 edgeTypeRed 0 b = 64 * 349145399296 := by
  rw [← o10Sum_R0_eq, o10Sum5_eq_card blueMask]
  rw [← lift64_card blueMask (fun u v => edgeTypeRedNoF u v ≠ 0) redNoF_iff_blueMask]
  have hsum : ∑ b ∈ Finset.range 22, count0 edgeTypeRed 0 b =
      ∑ b ∈ Finset.range 22, count0 edgeTypeRedNoF 0 b :=
    Finset.sum_congr rfl fun b _ => count0_red_a0_eq_noF b
  rw [hsum]
  set S := Finset.univ.filter fun f : Fin 7 → Fin 2048 =>
    f 0 = 0 ∧ ∀ p ∈ orderedPairs 7, edgeTypeRedNoF (f p.1) (f p.2) ≠ 0
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := degB7 edgeTypeRedNoF)
    (fun f _ => Finset.mem_range.mpr (degB7_lt22 _ f))]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.card_eq_sum_ones]; unfold count0; apply congrArg Finset.card; ext f
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha0 : degA7 edgeTypeRedNoF f = 0 := by
    unfold degA7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; unfold edgeTypeRedNoF; split_ifs <;> simp_all
  simp [ha0, isValid7, and_assoc]

theorem sum_count0_blue_b0 :
    ∑ a ∈ Finset.range 22, count0 edgeTypeBlue a 0 = 64 * 416922992640 := by
  rw [← o10Sum_B0_eq, o10Sum5_eq_card redAllMask]
  rw [← lift64_card redAllMask (fun u v => edgeTypeBlue u v ≠ 0 ∧ edgeTypeBlue u v ≠ 3) blueNoW_iff_redAllMask]
  set S := Finset.univ.filter fun f : Fin 7 → Fin 2048 =>
    f 0 = 0 ∧ ∀ p ∈ orderedPairs 7, edgeTypeBlue (f p.1) (f p.2) ≠ 0 ∧ edgeTypeBlue (f p.1) (f p.2) ≠ 3
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := degA7 edgeTypeBlue)
    (fun f _ => Finset.mem_range.mpr (degA7_lt22 _ f))]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.card_eq_sum_ones]; unfold count0; apply congrArg Finset.card; ext f
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb_iff : degB7 edgeTypeBlue f = 0 ↔ ∀ p ∈ orderedPairs 7, edgeTypeBlue (f p.1) (f p.2) ≠ 3 := by
    unfold degB7; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  unfold isValid7
  constructor
  · rintro ⟨hf0, hv, ha, hb⟩; exact ⟨⟨hf0, fun p hp => ⟨hv p hp, hb_iff.mp hb p hp⟩⟩, ha⟩
  · rintro ⟨⟨hf0, hboth⟩, ha⟩
    exact ⟨hf0, fun p hp => (hboth p hp).1, ha, hb_iff.mpr fun p hp => (hboth p hp).2⟩

/-! ### Part 6: Exact 62-Term Polynomial Extraction (`39` Red + `23` Blue) -/

def coeffRed7 (a b : Nat) : Nat :=
  match a, b with
  | 0, 0  => 20094619157551
  | 0, 1  => 1550274745782
  | 0, 2  => 554545146120
  | 0, 3  => 106461008360
  | 0, 4  => 30752686650
  | 0, 5  => 5630209074
  | 0, 6  => 2327020633
  | 0, 7  => 433976340
  | 0, 8  => 186144630
  | 0, 9  => 66390100
  | 0, 10 => 4274319
  | 0, 11 => 2840040
  | 0, 12 => 1955345
  | 1, 0  => 10046613427200
  | 1, 1  => 792569057280
  | 1, 2  => 239881420800
  | 1, 3  => 32113643520
  | 1, 4  => 6995788800
  | 1, 5  => 541900800
  | 1, 6  => 552437760
  | 2, 0  => 3467449466880
  | 2, 1  => 368781557760
  | 2, 2  => 60114862080
  | 2, 3  => 2697461760
  | 2, 4  => 1156055040
  | 3, 0  => 536863703040
  | 3, 1  => 35645030400
  | 3, 2  => 2215772160
  | 4, 0  => 182818406400
  | 4, 1  => 17003642880
  | 4, 2  => 1661829120
  | 5, 0  => 16019619840
  | 6, 0  => 19852951552
  | 6, 1  => 1348730880
  | 7, 0  => 1651507200
  | 8, 0  => 825753600
  | 9, 0  => 550502400
  | 10, 0 => 22020096
  | 12, 0 => 36700160
  | _, _  => 0

def coeffBlue7 (a b : Nat) : Nat :=
  match a, b with
  | 0, 0 => 13915599667200
  | 0, 1 => 1534663065600
  | 0, 2 => 479040307200
  | 0, 3 => 34609397760
  | 1, 0 => 9239191879680
  | 1, 1 => 1685528248320
  | 1, 2 => 382365204480
  | 1, 3 => 7586611200
  | 2, 0 => 2857768058880
  | 2, 1 => 1161835315200
  | 2, 2 => 327597096960
  | 2, 3 => 13439139840
  | 3, 0 => 656639262720
  | 3, 1 => 464734126080
  | 3, 2 => 171674173440
  | 3, 3 => 17196318720
  | 4, 0 => 13872660480
  | 4, 1 => 105779036160
  | 4, 2 => 107513118720
  | 4, 3 => 5852528640
  | 5, 2 => 31791513600
  | 5, 3 => 10621255680
  | 6, 3 => 5310627840
  | _, _ => 0

def packFrom (f : Nat → Nat) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bindNat (packFrom f (offset + 1) n) fun rest =>
      bindNat (f offset) fun v => v + 72057594037927936 * rest

lemma packFrom_eq_sum (f : Nat → Nat) : ∀ (n offset : Nat),
    packFrom f offset n = ∑ k ∈ Finset.range n, f (offset + k) * 2 ^ (56 * k)
  | 0, _ => by simp [packFrom]
  | n + 1, offset => by
    unfold packFrom
    simp only [bindNat_eq]
    rw [packFrom_eq_sum f n (offset + 1), Finset.sum_range_succ', mul_zero, pow_zero, mul_one, add_zero]
    rw [add_comm, Finset.mul_sum]
    apply congrArg (· + f offset)
    apply Finset.sum_congr rfl; intro k _
    have hpow : 72057594037927936 * 2 ^ (56 * k) = 2 ^ (56 * (k + 1)) := by
      have h56 : (72057594037927936 : Nat) = 2 ^ 56 := by decide
      rw [h56, ← pow_add]; congr 1; omega
    have hidx : offset + 1 + k = offset + (k + 1) := by omega
    rw [hidx, ← mul_assoc, mul_comm 72057594037927936, mul_assoc, hpow]

lemma countEdge_eq_of_packFrom (mode : Nat) (v0 v1 : Fin 2048) (h01 : modeT mode v0 v1 ≠ 0)
    (target : Nat) (hsum : sumL1 mode v0 v1 = target)
    (expected : Nat → Nat → Nat)
    (hbound : ∀ a < 22, ∀ b < 22, expected a b < 2 ^ 56)
    (hpack : packFrom (fun k => expected (k / 22) (k % 22)) 0 484 = target) :
    ∀ a < 22, ∀ b < 22, countEdge (modeT mode) v0 v1 a b = expected a b := by
  have h1 := sumL1_eq_packed_countEdge mode v0 v1 h01
  have h2 : ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, expected a b * monomNat a b = target := by
    rw [← hpack, packFrom_eq_sum]
    simp_rw [zero_add, monomNat_eq_pow]
    let e : (Fin 22 × Fin 22) ≃ Fin 484 :=
      { toFun := fun p => ⟨22 * p.1.val + p.2.val, by omega⟩
        invFun := fun k => (⟨k.val / 22, by omega⟩, ⟨k.val % 22, by omega⟩)
        left_inv := fun p => by ext <;> dsimp <;> omega
        right_inv := fun k => by ext; dsimp; omega }
    rw [← Fin.sum_univ_eq_sum_range (n := 484), ← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro a _
    rw [← Fin.sum_univ_eq_sum_range (n := 22)]
    apply Finset.sum_congr rfl; intro b _
    have hd : (22 * a.val + b.val) / 22 = a.val := by omega
    have hm : (22 * a.val + b.val) % 22 = b.val := by omega
    simp [e, hd, hm]
  exact coeff_eq_of_packed_eq (countEdge (modeT mode) v0 v1) expected
    (fun a _ b _ => countEdge_lt_2pow56 _ _ _ _ _) hbound (by rw [← h1, hsum, h2])

def expectedRedF (a b : Nat) : Nat := (a * coeffRed7 a b) / 672
def expectedRedW (a b : Nat) : Nat := if a == 0 then (b * coeffRed7 0 b) / 147 else 0
def expectedBlueF (a b : Nat) : Nat := (a * coeffBlue7 a b) / 672

def expectedBlueW (a b : Nat) : Nat :=
  match a, b with
  | 0, 1 => 10439884800
  | 0, 2 => 6517555200
  | 0, 3 => 706314240
  | _, _ => 0

set_option maxRecDepth 4096 in
lemma pack_RedF_ok : packFrom (fun k => expectedRedF (k / 22) (k % 22)) 0 484 = targetRedF := by rfl
set_option maxRecDepth 4096 in
lemma pack_RedW_ok : packFrom (fun k => expectedRedW (k / 22) (k % 22)) 0 484 = targetRedW := by rfl
set_option maxRecDepth 4096 in
lemma pack_BlueF_ok : packFrom (fun k => expectedBlueF (k / 22) (k % 22)) 0 484 = targetBlueF := by rfl
set_option maxRecDepth 4096 in
lemma pack_BlueW1039_ok : packFrom (fun k => expectedBlueW (k / 22) (k % 22)) 0 484 = targetBlueW1039 := by rfl
set_option maxRecDepth 4096 in
lemma pack_BlueW1279_ok : packFrom (fun k => expectedBlueW (k / 22) (k % 22)) 0 484 = targetBlueW1279 := by rfl

lemma expectedRedF_lt : ∀ a : Fin 22, ∀ b : Fin 22, expectedRedF a.val b.val < 2 ^ 56 := by decide
lemma expectedRedW_lt : ∀ a : Fin 22, ∀ b : Fin 22, expectedRedW a.val b.val < 2 ^ 56 := by decide
lemma expectedBlueF_lt : ∀ a : Fin 22, ∀ b : Fin 22, expectedBlueF a.val b.val < 2 ^ 56 := by decide
lemma expectedBlueW_lt : ∀ a : Fin 22, ∀ b : Fin 22, expectedBlueW a.val b.val < 2 ^ 56 := by decide

lemma check_RedF_div : ∀ a : Fin 22, ∀ b : Fin 22,
    672 * expectedRedF a.val b.val = a.val * coeffRed7 a.val b.val := by decide

lemma check_RedW_div : ∀ b : Fin 22,
    147 * expectedRedW 0 b.val = b.val * coeffRed7 0 b.val := by decide

lemma check_BlueF_div : ∀ a : Fin 22, ∀ b : Fin 22,
    672 * expectedBlueF a.val b.val = a.val * coeffBlue7 a.val b.val := by decide

lemma check_Red00 :
    coeffRed7 0 0 + ∑ b ∈ Finset.Ico 1 22, coeffRed7 0 b = 64 * 349145399296 := by
  decide

lemma check_BlueW_table :
    ∀ b : Fin 22, b.val ≥ 1 →
      b.val * coeffBlue7 0 b.val = 21 * (6 * expectedBlueW 0 b.val + expectedBlueW 0 b.val) := by
  decide

lemma check_Blue00 :
    coeffBlue7 0 0 + ∑ a ∈ Finset.Ico 1 22, coeffBlue7 a 0 = 64 * 416922992640 := by
  decide


end RamseyK7
