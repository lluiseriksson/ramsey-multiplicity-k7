import RamseyK7.Bridge

/-!
# Main World-Record Theorems for the `K_7` Ramsey Multiplicity Constant `c_7` (`C89d`)

Proves end-to-end in Lean 4 + Mathlib (0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only):

1. `ramsey_k7_unified_poly`: For all `q, r ∈ [0, 1]`, `IsRamseyMultUpperBound 7 (Phi7_2048 q r)`.
2. `ramsey_k7_world_record_exact`: Exact rational certificate at `(q, r) = (55/146, 377/436)`:
   `Phi7_2048 (55/146) (377/436) = 51905583129709409365632866412693292202731711833207129650509444029601 / 79742878139736161155235130840362206339188136082742403971846541325394509824`.
3. `ramsey_k7_world_record`: New all-time world record for `c_7`:
   `IsRamseyMultUpperBound 7 ((682530529 : ℝ) / 10 ^ 9 * (2 : ℝ) ^ (-(20 : ℤ)))`
   (`< 0.682530529 * 2^{-20}`, strictly improving Demirbas's `0.6825446528... * 2^{-20}`).
4. `ramsey_k7_dyadic_record`: Dyadic certificate at `(q, r) = (193/512, 443/512)`:
   `IsRamseyMultUpperBound 7 ((682530557 : ℝ) / 10 ^ 9 * (2 : ℝ) ^ (-(20 : ℤ)))`.
-/

namespace RamseyK7

/-- Unified 2-parameter polynomial upper bound for the `K_7` Ramsey multiplicity constant `c_7`:
    for every `q, r ∈ [0, 1]`, `c_7 ≤ Phi7_2048 q r`. -/
theorem ramsey_k7_unified_poly (q r : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsRamseyMultUpperBound 7 (Phi7_2048 q r) := by
  rw [← monoPhi_W2048_bd q r]
  exact graphon_isRamseyMultUpperBound (by simp) 7 (W2048_bd q r)
    (W2048_bd_unit hq0 hq1 hr0 hr1) (W2048_bd_symm q r)

/-- Exact 68-digit rational evaluation at `(q, r) = (55/146, 377/436)`. -/
theorem ramsey_k7_world_record_exact :
    Phi7_2048 ((55 : ℝ) / 146) ((377 : ℝ) / 436) =
      (51905583129709409365632866412693292202731711833207129650509444029601 : ℝ) /
      (79742878139736161155235130840362206339188136082742403971846541325394509824 : ℝ) := by
  unfold Phi7_2048 P_red7 P_blue7
  norm_num

/-- New all-time world record upper bound on the `K_7` Ramsey multiplicity constant `c_7`:
    `c_7 ≤ 0.682530529 * 2^{-20}` (achieved at `(q, r) = (55/146, 377/436)` with exact value
    `0.682530528186404... * 2^{-20}`). -/
theorem ramsey_k7_world_record :
    IsRamseyMultUpperBound 7 ((682530529 : ℝ) / 10 ^ 9 * (2 : ℝ) ^ (-(20 : ℤ))) := by
  have h1 := ramsey_k7_unified_poly ((55 : ℝ) / 146) ((377 : ℝ) / 436)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.mono ?_
  rw [ramsey_k7_world_record_exact]
  norm_num

/-- Dyadic rational certificate at `(q, r) = (193/512, 443/512)`:
    `c_7 ≤ 0.682530557 * 2^{-20}` (exact value `0.682530556541923... * 2^{-20}`). -/
theorem ramsey_k7_dyadic_record :
    IsRamseyMultUpperBound 7 ((682530557 : ℝ) / 10 ^ 9 * (2 : ℝ) ^ (-(20 : ℤ))) := by
  have h1 := ramsey_k7_unified_poly ((193 : ℝ) / 512) ((443 : ℝ) / 512)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.mono ?_
  unfold Phi7_2048 P_red7 P_blue7
  norm_num

end RamseyK7
