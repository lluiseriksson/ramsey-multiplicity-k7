import RamseyK7.CertBridge

namespace RamseyK7

set_option exponentiation.threshold 4096
set_option maxRecDepth 2048
set_option linter.constructorNameAsVariable false

open Finset BigOperators

private lemma eq_zero_of_sum22 (f g : Nat → Nat) (c : Nat)
    (hf : Finset.sum (Finset.range 22) f = c)
    (hg : g 0 + Finset.sum (Finset.Ico 1 22) g = c)
    (hrest : ∀ k ∈ Finset.Ico 1 22, f k = g k) :
    f 0 = g 0 := by
  have hrange : Finset.range 22 = insert 0 (Finset.Ico 1 22) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnotmem : (0 : Nat) ∉ Finset.Ico 1 22 := by simp
  rw [hrange, Finset.sum_insert hnotmem] at hf
  rw [Finset.sum_congr rfl hrest] at hf
  exact Nat.add_right_cancel (hf.trans hg.symm)

theorem count0_red_eq (a b : Nat) (ha : a < 22) (hb : b < 22) :
    count0 edgeTypeRed a b = coeffRed7 a b := by
  have hRF := countEdge_eq_of_packFrom 2 0 256 (by decide) targetRedF sumL1_RedF_eq
    expectedRedF (fun x hx y hy => expectedRedF_lt ⟨x, hx⟩ ⟨y, hy⟩) pack_RedF_ok
  have hRW := countEdge_eq_of_packFrom 0 0 1039 (by decide) targetRedW sumL1_RedW_eq
    expectedRedW (fun x hx y hy => expectedRedW_lt ⟨x, hx⟩ ⟨y, hy⟩) pack_RedW_ok
  have hT2 : modeT 2 = edgeTypeRed := rfl
  have hT0 : modeT 0 = edgeTypeRedNoF := rfl
  rw [hT2] at hRF
  rw [hT0] at hRW
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0
      exact eq_zero_of_sum22 (fun b => count0 edgeTypeRed 0 b) (fun b => coeffRed7 0 b) (64 * 349145399296)
        sum_count0_red_a0 check_Red00 fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk22 : k < 22 := (Finset.mem_Ico.mp hk).2
          have h1 := mul_count0_red_W k
          rw [hRW 0 (Nat.zero_lt_succ 21) k hk22] at h1
          have h2 : 147 * expectedRedW 0 k = k * coeffRed7 0 k := check_RedW_div ⟨k, hk22⟩
          exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) (h1.trans h2)
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have h1 := mul_count0_red_W b
      rw [hRW 0 (Nat.zero_lt_succ 21) b hb] at h1
      have h2 : 147 * expectedRedW 0 b = b * coeffRed7 0 b := check_RedW_div ⟨b, hb⟩
      exact Nat.eq_of_mul_eq_mul_left hbpos (h1.trans h2)
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have h1 := mul_count0_red_F a b
    rw [hRF a ha b hb] at h1
    have h2 : 672 * expectedRedF a b = a * coeffRed7 a b := check_RedF_div ⟨a, ha⟩ ⟨b, hb⟩
    exact Nat.eq_of_mul_eq_mul_left hapos (h1.trans h2)

theorem count0_blue_eq (a b : Nat) (ha : a < 22) (hb : b < 22) :
    count0 edgeTypeBlue a b = coeffBlue7 a b := by
  have hBF := countEdge_eq_of_packFrom 3 0 256 (by decide) targetBlueF sumL1_BlueF_eq
    expectedBlueF (fun x hx y hy => expectedBlueF_lt ⟨x, hx⟩ ⟨y, hy⟩) pack_BlueF_ok
  have hBW1039 := countEdge_eq_of_packFrom 1 0 1039 (by decide) targetBlueW1039 sumL1_BlueW1039_eq
    expectedBlueW (fun x hx y hy => expectedBlueW_lt ⟨x, hx⟩ ⟨y, hy⟩) pack_BlueW1039_ok
  have hBW1279 := countEdge_eq_of_packFrom 1 0 1279 (by decide) targetBlueW1279 sumL1_BlueW1279_eq
    expectedBlueW (fun x hx y hy => expectedBlueW_lt ⟨x, hx⟩ ⟨y, hy⟩) pack_BlueW1279_ok
  have hT3 : modeT 3 = edgeTypeBlue := rfl
  have hT1 : modeT 1 = edgeTypeBlueNoF := rfl
  rw [hT3] at hBF
  rw [hT1] at hBW1039 hBW1279
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0
      exact eq_zero_of_sum22 (fun a => count0 edgeTypeBlue a 0) (fun a => coeffBlue7 a 0) (64 * 416922992640)
        sum_count0_blue_b0 check_Blue00 fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk22 : k < 22 := (Finset.mem_Ico.mp hk).2
          have h1 := mul_count0_blue_F k 0
          rw [hBF k hk22 0 (Nat.zero_lt_succ 21)] at h1
          have h2 : 672 * expectedBlueF k 0 = k * coeffBlue7 k 0 :=
            check_BlueF_div ⟨k, hk22⟩ ⟨0, Nat.zero_lt_succ 21⟩
          exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) (h1.trans h2)
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have h1 := mul_count0_blue_W b
      rw [hBW1039 0 (Nat.zero_lt_succ 21) b hb, hBW1279 0 (Nat.zero_lt_succ 21) b hb] at h1
      have h2 : b * coeffBlue7 0 b = 21 * (6 * expectedBlueW 0 b + expectedBlueW 0 b) :=
        check_BlueW_table ⟨b, hb⟩ hbpos
      exact Nat.eq_of_mul_eq_mul_left hbpos (h1.trans h2.symm)
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have h1 := mul_count0_blue_F a b
    rw [hBF a ha b hb] at h1
    have h2 : 672 * expectedBlueF a b = a * coeffBlue7 a b := check_BlueF_div ⟨a, ha⟩ ⟨b, hb⟩
    exact Nat.eq_of_mul_eq_mul_left hapos (h1.trans h2)

/-! ### Part 7: Exact Real Polynomial `Phi7_2048 q r` and `monoPhi_W2048_bd` -/

/-- Exact 39-term Red `K_7` polynomial (normalized by `1/2048` via vertex-transitivity). -/
def P_red7 (q r : ℝ) : ℝ :=
  (20094619157551 : ℝ) +
  (1550274745782 : ℝ) * r +
  (554545146120 : ℝ) * r ^ 2 +
  (106461008360 : ℝ) * r ^ 3 +
  (30752686650 : ℝ) * r ^ 4 +
  (5630209074 : ℝ) * r ^ 5 +
  (2327020633 : ℝ) * r ^ 6 +
  (433976340 : ℝ) * r ^ 7 +
  (186144630 : ℝ) * r ^ 8 +
  (66390100 : ℝ) * r ^ 9 +
  (4274319 : ℝ) * r ^ 10 +
  (2840040 : ℝ) * r ^ 11 +
  (1955345 : ℝ) * r ^ 12 +
  q * ((10046613427200 : ℝ) + (792569057280 : ℝ) * r + (239881420800 : ℝ) * r ^ 2 +
       (32113643520 : ℝ) * r ^ 3 + (6995788800 : ℝ) * r ^ 4 + (541900800 : ℝ) * r ^ 5 + (552437760 : ℝ) * r ^ 6) +
  q ^ 2 * ((3467449466880 : ℝ) + (368781557760 : ℝ) * r + (60114862080 : ℝ) * r ^ 2 +
           (2697461760 : ℝ) * r ^ 3 + (1156055040 : ℝ) * r ^ 4) +
  q ^ 3 * ((536863703040 : ℝ) + (35645030400 : ℝ) * r + (2215772160 : ℝ) * r ^ 2) +
  q ^ 4 * ((182818406400 : ℝ) + (17003642880 : ℝ) * r + (1661829120 : ℝ) * r ^ 2) +
  q ^ 5 * (16019619840 : ℝ) +
  q ^ 6 * ((19852951552 : ℝ) + (1348730880 : ℝ) * r) +
  q ^ 7 * (1651507200 : ℝ) +
  q ^ 8 * (825753600 : ℝ) +
  q ^ 9 * (550502400 : ℝ) +
  q ^ 10 * (22020096 : ℝ) +
  q ^ 12 * (36700160 : ℝ)

/-- Exact 23-term Blue `K_7` polynomial in `(u, v) = (1 - q, 1 - r)`. -/
def P_blue7 (u v : ℝ) : ℝ :=
  (13915599667200 : ℝ) + (1534663065600 : ℝ) * v + (479040307200 : ℝ) * v ^ 2 + (34609397760 : ℝ) * v ^ 3 +
  u * ((9239191879680 : ℝ) + (1685528248320 : ℝ) * v + (382365204480 : ℝ) * v ^ 2 + (7586611200 : ℝ) * v ^ 3) +
  u ^ 2 * ((2857768058880 : ℝ) + (1161835315200 : ℝ) * v + (327597096960 : ℝ) * v ^ 2 + (13439139840 : ℝ) * v ^ 3) +
  u ^ 3 * ((656639262720 : ℝ) + (464734126080 : ℝ) * v + (171674173440 : ℝ) * v ^ 2 + (17196318720 : ℝ) * v ^ 3) +
  u ^ 4 * ((13872660480 : ℝ) + (105779036160 : ℝ) * v + (107513118720 : ℝ) * v ^ 2 + (5852528640 : ℝ) * v ^ 3) +
  u ^ 5 * ((31791513600 : ℝ) * v ^ 2 + (10621255680 : ℝ) * v ^ 3) +
  u ^ 6 * ((5310627840 : ℝ) * v ^ 3)

/-- Exact closed-form `K_7` Ramsey multiplicity of the 2048-block boundary graphon `W2048_bd q r`. -/
noncomputable def Phi7_2048 (q r : ℝ) : ℝ :=
  (P_red7 q r + P_blue7 (1 - q) (1 - r)) / (2048 : ℝ) ^ 6

private lemma cliqueSum7_eq_poly (T : Fin 2048 → Fin 2048 → Nat) (x y : ℝ)
    (hTlt : ∀ u v, T u v < 4)
    (htrans : ∀ u : Fin 2048, ∃ g : Fin 2048 → Fin 2048,
      Function.Bijective g ∧ (∀ a b, T (g a) (g b) = T a b) ∧ g 0 = u) :
    cliqueSum 7 (fun u v => match T u v with | 0 => (0 : ℝ) | 1 => 1 | 2 => x | _ => y) =
      (2048 : ℝ) * ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, (count0 T a b : ℝ) * x ^ a * y ^ b := by
  let W : Fin 2048 → Fin 2048 → ℝ := fun u v => match T u v with | 0 => 0 | 1 => 1 | 2 => x | _ => y
  have hprod : ∀ f : Fin 7 → Fin 2048,
      ∏ p ∈ orderedPairs 7, W (f p.1) (f p.2) =
      if isValid7 T f then x ^ (degA7 T f) * y ^ (degB7 T f) else 0 := by
    intro f
    by_cases hv : isValid7 T f
    · rw [if_pos hv]
      have hsplit : ∏ p ∈ orderedPairs 7, W (f p.1) (f p.2) =
          (∏ _p ∈ (orderedPairs 7).filter (fun p => T (f p.1) (f p.2) = 2), x) *
          (∏ _p ∈ (orderedPairs 7).filter (fun p => T (f p.1) (f p.2) = 3), y) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (orderedPairs 7) (fun p => T (f p.1) (f p.2) = 2)]
        congr 1
        · apply Finset.prod_congr rfl; intro p hp
          have h2 := (Finset.mem_filter.mp hp).2; simp [W, h2]
        · rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => T (f p.1) (f p.2) = 3)]
          have hones : ∏ p ∈ ((orderedPairs 7).filter (fun p => ¬ T (f p.1) (f p.2) = 2)).filter
              (fun p => ¬ T (f p.1) (f p.2) = 3), W (f p.1) (f p.2) = 1 := by
            apply Finset.prod_eq_one; intro p hp
            simp only [Finset.mem_filter] at hp
            have h0 := hv p hp.1.1
            have h2 := hp.1.2
            have h3 := hp.2
            have hlt := hTlt (f p.1) (f p.2)
            dsimp [W]
            match h : T (f p.1) (f p.2) with
            | 0 => exact absurd h h0
            | 1 => rfl
            | 2 => exact absurd h h2
            | 3 => exact absurd h h3
            | _ + 4 => omega
          rw [hones, mul_one]
          have hfilt3 : ((orderedPairs 7).filter fun p => ¬ T (f p.1) (f p.2) = 2).filter (fun p => T (f p.1) (f p.2) = 3) =
              (orderedPairs 7).filter (fun p => T (f p.1) (f p.2) = 3) := by
            ext p; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨hp, _⟩, h3⟩; exact ⟨hp, h3⟩
            · rintro ⟨hp, h3⟩; exact ⟨⟨hp, by omega⟩, h3⟩
          rw [hfilt3]
          apply Finset.prod_congr rfl; intro p hp
          have h3 := (Finset.mem_filter.mp hp).2; simp [W, h3]
      rw [hsplit, Finset.prod_const, Finset.prod_const]; rfl
    · rw [if_neg hv]
      unfold isValid7 at hv; push Not at hv
      obtain ⟨p, hp, h0⟩ := hv
      exact Finset.prod_eq_zero hp (by simp [W, h0])
  change ∑ f : Fin 7 → Fin 2048, ∏ p ∈ orderedPairs 7, W (f p.1) (f p.2) = _
  simp_rw [hprod, ← Finset.sum_filter]
  -- Partition by `f 0 = u` and use vertex-transitivity!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin 7 → Fin 2048 => f 0)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hu_eq : ∀ u : Fin 2048,
      ∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 2048 => isValid7 T f).filter (fun f => f 0 = u),
        x ^ (degA7 T f) * y ^ (degB7 T f) =
      ∑ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 2048 => isValid7 T f).filter (fun f => f 0 = 0),
        x ^ (degA7 T f) * y ^ (degB7 T f) := by
    intro u
    obtain ⟨g, hbij, hT, hg0⟩ := htrans u
    symm
    apply Finset.sum_nbij (fun f => g ∘ f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨(aut_preserves_isValid7 hT f).mpr hf.1, by simp [hf.2, hg0]⟩
    · intro f1 _ f2 _ heq; funext i; exact hbij.1 (congrFun heq i)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let e := Equiv.ofBijective g hbij
      have he : ∀ y, g (e.symm y) = y := fun y => e.apply_symm_apply y
      have hcomp : g ∘ (e.symm ∘ f) = f := by funext i; exact he (f i)
      refine ⟨e.symm ∘ f, ?_, hcomp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(aut_preserves_isValid7 hT _).mp (by rw [hcomp]; exact hf.1),
             by apply hbij.1; change g (e.symm (f 0)) = g 0; rw [he, hf.2, hg0]⟩
    · intro f _; rw [aut_preserves_degA7 hT, aut_preserves_degB7 hT]
  rw [Finset.sum_congr rfl (fun u _ => hu_eq u), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply congrArg ((2048 : ℝ) * ·)
  rw [← Finset.sum_product']
  have hmaps : ∀ f ∈ (Finset.univ.filter fun f : Fin 7 → Fin 2048 => isValid7 T f).filter (fun f => f 0 = 0),
      (degA7 T f, degB7 T f) ∈ Finset.range 22 ×ˢ Finset.range 22 := by
    intro f _; simp [degA7_lt22, degB7_lt22]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro ab _
  rcases ab with ⟨a, b⟩
  refine Eq.trans (Finset.sum_congr (g := fun _ => x ^ a * y ^ b) rfl fun f hf => ?_) ?_
  · rw [Finset.mem_filter] at hf
    injection hf.2 with h1 h2
    rw [h1, h2]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    apply congrArg (· * (x ^ a * y ^ b))
    apply congrArg (fun n : Nat => (n : ℝ))
    unfold count0; apply congrArg Finset.card; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hv, hf0⟩, ha, hb⟩ => ⟨hf0, hv, ha, hb⟩, fun ⟨hf0, hv, ha, hb⟩ => ⟨⟨hv, hf0⟩, ha, hb⟩⟩

private lemma sum_range22_trunc (f : Nat → ℝ) (k : Nat) (hk : k ≤ 22)
    (hz : ∀ j, k ≤ j → j < 22 → f j = 0) :
    ∑ j ∈ Finset.range 22, f j = ∑ j ∈ Finset.range k, f j := by
  symm
  refine Finset.sum_subset (Finset.range_mono hk) ?_
  intro j hj hnot
  exact hz j (by simp only [Finset.mem_range] at hnot; omega) (Finset.mem_range.mp hj)

private lemma coeffRed7_zero_of_ge13 (a b : Nat) (ha : 13 ≤ a) : coeffRed7 a b = 0 := by
  have h : a ≥ 13 := ha
  match a, b with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => omega
  | _ + 13, _ => rfl

private lemma coeffBlue7_zero_of_ge7 (a b : Nat) (ha : 7 ≤ a) : coeffBlue7 a b = 0 := by
  match a, b with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => omega
  | _ + 7, _ => rfl

private lemma coeffBlue7_zero_of_b_ge4 (a b : Nat) (hb : 4 ≤ b) : coeffBlue7 a b = 0 := by
  match a, b with
  | _, 0 | _, 1 | _, 2 | _, 3 => omega
  | 0, _ + 4 | 1, _ + 4 | 2, _ + 4 | 3, _ + 4 | 4, _ + 4 | 5, _ + 4 | 6, _ + 4 | _ + 7, _ + 4 => rfl

private lemma sum_coeffRed7_row (a : Nat) (k : Nat) (hk : k ≤ 22) (q r : ℝ)
    (hz : ∀ j : Fin 22, k ≤ j.val → coeffRed7 a j.val = 0) :
    ∑ b ∈ Finset.range 22, (coeffRed7 a b : ℝ) * q ^ a * r ^ b =
    ∑ b ∈ Finset.range k, (coeffRed7 a b : ℝ) * q ^ a * r ^ b := by
  apply sum_range22_trunc _ k hk
  intro j hjk hj22; rw [hz ⟨j, hj22⟩ hjk]; simp

private lemma sum_range13 (f : Nat → ℝ) :
    ∑ a ∈ Finset.range 13, f a =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma sum_coeffRed7_eq (q r : ℝ) :
    ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, (coeffRed7 a b : ℝ) * q ^ a * r ^ b = P_red7 q r := by
  rw [sum_range22_trunc _ 13 (by decide) (fun a ha _ => by
    apply Finset.sum_eq_zero; intro b _; rw [coeffRed7_zero_of_ge13 a b ha]; simp)]
  rw [sum_range13]
  rw [sum_coeffRed7_row 0 13 (by decide) q r (by decide),
      sum_coeffRed7_row 1 7 (by decide) q r (by decide),
      sum_coeffRed7_row 2 5 (by decide) q r (by decide),
      sum_coeffRed7_row 3 3 (by decide) q r (by decide),
      sum_coeffRed7_row 4 3 (by decide) q r (by decide),
      sum_coeffRed7_row 5 1 (by decide) q r (by decide),
      sum_coeffRed7_row 6 2 (by decide) q r (by decide),
      sum_coeffRed7_row 7 1 (by decide) q r (by decide),
      sum_coeffRed7_row 8 1 (by decide) q r (by decide),
      sum_coeffRed7_row 9 1 (by decide) q r (by decide),
      sum_coeffRed7_row 10 1 (by decide) q r (by decide),
      sum_coeffRed7_row 11 0 (by decide) q r (by decide),
      sum_coeffRed7_row 12 1 (by decide) q r (by decide)]
  have r0 : ∑ b ∈ Finset.range 13, (coeffRed7 0 b : ℝ) * q ^ 0 * r ^ b =
      (20094619157551 : ℝ) + (1550274745782 : ℝ) * r + (554545146120 : ℝ) * r ^ 2 +
      (106461008360 : ℝ) * r ^ 3 + (30752686650 : ℝ) * r ^ 4 + (5630209074 : ℝ) * r ^ 5 +
      (2327020633 : ℝ) * r ^ 6 + (433976340 : ℝ) * r ^ 7 + (186144630 : ℝ) * r ^ 8 +
      (66390100 : ℝ) * r ^ 9 + (4274319 : ℝ) * r ^ 10 + (2840040 : ℝ) * r ^ 11 + (1955345 : ℝ) * r ^ 12 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]
  have r1 : ∑ b ∈ Finset.range 7, (coeffRed7 1 b : ℝ) * q ^ 1 * r ^ b =
      q * ((10046613427200 : ℝ) + (792569057280 : ℝ) * r + (239881420800 : ℝ) * r ^ 2 +
      (32113643520 : ℝ) * r ^ 3 + (6995788800 : ℝ) * r ^ 4 + (541900800 : ℝ) * r ^ 5 + (552437760 : ℝ) * r ^ 6) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r2 : ∑ b ∈ Finset.range 5, (coeffRed7 2 b : ℝ) * q ^ 2 * r ^ b =
      q ^ 2 * ((3467449466880 : ℝ) + (368781557760 : ℝ) * r + (60114862080 : ℝ) * r ^ 2 +
      (2697461760 : ℝ) * r ^ 3 + (1156055040 : ℝ) * r ^ 4) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r3 : ∑ b ∈ Finset.range 3, (coeffRed7 3 b : ℝ) * q ^ 3 * r ^ b =
      q ^ 3 * ((536863703040 : ℝ) + (35645030400 : ℝ) * r + (2215772160 : ℝ) * r ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r4 : ∑ b ∈ Finset.range 3, (coeffRed7 4 b : ℝ) * q ^ 4 * r ^ b =
      q ^ 4 * ((182818406400 : ℝ) + (17003642880 : ℝ) * r + (1661829120 : ℝ) * r ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r5 : ∑ b ∈ Finset.range 1, (coeffRed7 5 b : ℝ) * q ^ 5 * r ^ b = q ^ 5 * (16019619840 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r6 : ∑ b ∈ Finset.range 2, (coeffRed7 6 b : ℝ) * q ^ 6 * r ^ b =
      q ^ 6 * ((19852951552 : ℝ) + (1348730880 : ℝ) * r) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r7 : ∑ b ∈ Finset.range 1, (coeffRed7 7 b : ℝ) * q ^ 7 * r ^ b = q ^ 7 * (1651507200 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r8 : ∑ b ∈ Finset.range 1, (coeffRed7 8 b : ℝ) * q ^ 8 * r ^ b = q ^ 8 * (825753600 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r9 : ∑ b ∈ Finset.range 1, (coeffRed7 9 b : ℝ) * q ^ 9 * r ^ b = q ^ 9 * (550502400 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r10 : ∑ b ∈ Finset.range 1, (coeffRed7 10 b : ℝ) * q ^ 10 * r ^ b = q ^ 10 * (22020096 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  have r11 : ∑ b ∈ Finset.range 0, (coeffRed7 11 b : ℝ) * q ^ 11 * r ^ b = 0 := by
    simp only [Finset.sum_range_zero]
  have r12 : ∑ b ∈ Finset.range 1, (coeffRed7 12 b : ℝ) * q ^ 12 * r ^ b = q ^ 12 * (36700160 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [coeffRed7]; ring
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, add_zero]
  unfold P_red7
  ring

private lemma sum_coeffBlue7_eq (u v : ℝ) :
    ∑ a ∈ Finset.range 22, ∑ b ∈ Finset.range 22, (coeffBlue7 a b : ℝ) * u ^ a * v ^ b = P_blue7 u v := by
  rw [sum_range22_trunc _ 7 (by decide) (fun a ha _ => by
    apply Finset.sum_eq_zero; intro b _; rw [coeffBlue7_zero_of_ge7 a b ha]; simp)]
  have hinner : ∀ a ∈ Finset.range 7,
      ∑ b ∈ Finset.range 22, (coeffBlue7 a b : ℝ) * u ^ a * v ^ b =
      ∑ b ∈ Finset.range 4, (coeffBlue7 a b : ℝ) * u ^ a * v ^ b := fun a _ =>
    sum_range22_trunc _ 4 (by decide) (fun b hb _ => by rw [coeffBlue7_zero_of_b_ge4 a b hb]; simp)
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeffBlue7, Nat.cast_zero, zero_mul, add_zero, zero_add]
  unfold P_blue7
  ring

/-- Master exact polynomial identity for `monoPhi 7 (W2048_bd q r)`! -/
theorem monoPhi_W2048_bd (q r : ℝ) :
    monoPhi 7 (W2048_bd q r) = Phi7_2048 q r := by
  unfold monoPhi cliqueDensity Phi7_2048
  have hcard : (Fintype.card (Fin 2048) : ℝ) = 2048 := by simp
  rw [hcard]
  have hcomp : (fun u v => 1 - W2048_bd q r u v) = W2048_blue q r := by
    funext u v; exact one_sub_W2048_bd q r u v
  rw [hcomp]
  have hred : cliqueSum 7 (W2048_bd q r) = (2048 : ℝ) * P_red7 q r := by
    have h := cliqueSum7_eq_poly edgeTypeRed q r edgeTypeRed_lt4
      (fun u => by obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u; exact ⟨g, hg.1, hg.2, h0⟩)
    have hWred : (fun u v => match edgeTypeRed u v with | 0 => (0 : ℝ) | 1 => 1 | 2 => q | _ => r) = W2048_bd q r := rfl
    rw [hWred] at h
    rw [h]; apply congrArg ((2048 : ℝ) * ·)
    rw [← sum_coeffRed7_eq q r]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    rw [count0_red_eq a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
  have hblue : cliqueSum 7 (W2048_blue q r) = (2048 : ℝ) * P_blue7 (1 - q) (1 - r) := by
    have h := cliqueSum7_eq_poly edgeTypeBlue (1 - q) (1 - r) edgeTypeBlue_lt4
      (fun u => by obtain ⟨g, hg, h0⟩ := vertex_transitive_aut2048 u; exact ⟨g, hg.1, hg.preserves_blue, h0⟩)
    have hWblue : (fun u v => match edgeTypeBlue u v with | 0 => (0 : ℝ) | 1 => 1 | 2 => 1 - q | _ => 1 - r) = W2048_blue q r := rfl
    rw [hWblue] at h
    rw [h]; apply congrArg ((2048 : ℝ) * ·)
    rw [← sum_coeffBlue7_eq (1 - q) (1 - r)]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    rw [count0_blue_eq a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
  rw [hred, hblue]
  have h2048 : (2048 : ℝ) ≠ 0 := by norm_num
  field_simp [h2048]

end RamseyK7
