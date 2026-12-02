import RamseyK7.BitMask1024
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Tauto

/-!
# Verified 2048-bit SWAR Popcount and Byte-Unrolled Bitmask Extraction

Proves exact mathematical specifications for `pop2048` and `extractMask2048N`
(defined in `RamseyK7.KernelCore`):
- `pop2048_eq` : `pop2048 x = (Finset.univ.filter fun i : Fin 2048 => x.testBit i.val).card`
- `extractMask2048N_nodup` : `(extractMask2048N m).Nodup`
- `mem_extractMask2048N` : `v ∈ extractMask2048N m ↔ v < 2048 ∧ m.testBit v = true`
- `sum_extractMask2048N` : exact `List.sum` ↔ `Finset.sum` bridge on `Fin 2048`
-/

namespace RamseyK7

set_option exponentiation.threshold 4096

open Finset BigOperators

/-- Factoring `∀ j : Fin 2048, P j = true` into `64 × 32` keeps kernel recursion depth ≤ 64. -/
lemma forall_fin2048 (P : Fin 2048 → Bool)
    (h : ∀ (a : Fin 64) (b : Fin 32), P ⟨32 * a.val + b.val, by omega⟩ = true) :
    ∀ j : Fin 2048, P j = true := by
  intro j
  have h1 := h ⟨j.val / 32, by omega⟩ ⟨j.val % 32, by omega⟩
  have heq : (⟨32 * (j.val / 32) + j.val % 32, by omega⟩ : Fin 2048) = j := by
    ext; dsimp; omega
  rwa [heq] at h1

/-- Helper: `x < 2 ^ 2048 ↔ x >>> 2048 = 0`. -/
lemma lt_two_pow_2048_of_shr (x : Nat) (h : x >>> 2048 = 0) : x < 2 ^ 2048 := by
  have hdiv : x / 2 ^ 2048 = 0 := by simpa [Nat.shiftRight_eq_div_pow] using h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 2048)).mp hdiv

lemma pop2048_eq (x : Nat) :
    pop2048 x = (Finset.univ.filter fun i : Fin 2048 => x.testBit i.val).card := by
  unfold pop2048
  simp only [bindNat_eq]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [beq_iff_eq, hx0, ite_false]
    rw [pop1024_eq, pop1024_eq]
    have htest_lo : ∀ i : Fin 1024, (x &&& mask1024).testBit i.val = x.testBit i.val := by
      intro i
      rw [Nat.testBit_and]
      have hm : mask1024.testBit i.val = true :=
        forall_fin1024 (fun j => mask1024.testBit j.val) (by decide) i
      rw [hm, Bool.and_true]
    have htest_hi : ∀ i : Fin 1024, (x >>> 1024).testBit i.val = x.testBit (1024 + i.val) := by
      intro i; rw [Nat.testBit_shiftRight]
    simp_rw [htest_lo, htest_hi, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsplit : ∑ i : Fin (1024 + 1024), (if x.testBit i.val then 1 else 0) =
        (∑ i : Fin 1024, (if x.testBit i.val then 1 else 0)) +
        (∑ i : Fin 1024, (if x.testBit (1024 + i.val) then 1 else 0)) := by
      rw [Fin.sum_univ_add]; rfl
    exact hsplit.symm

private lemma land_pow2_ne_zero (w k : Nat) :
    ((w &&& (2 ^ k)) != 0) = w.testBit k := by
  cases h : w.testBit k
  · simp only [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simp [h]
    · simp [hi]
  · simp only [bne_iff_ne, ne_eq]
    intro hzero
    have := congrArg (fun n => n.testBit k) hzero
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, h] at this
    simp at this

private lemma cons_if_nodup_mem (b : Bool) (x : Nat) (acc : List Nat)
    (hnd : acc.Nodup) (hnot : x ∉ acc) :
    (if b then x :: acc else acc).Nodup ∧
    ∀ v, v ∈ (if b then x :: acc else acc) ↔ (v ∈ acc ∨ (v = x ∧ b = true)) := by
  cases b
  · simp [hnd]
  · simp [List.nodup_cons, hnd, hnot, or_comm]

private lemma extractByteN_nodup_mem (base w : Nat) (acc : List Nat)
    (hnd : acc.Nodup) (hdisj : ∀ v ∈ acc, v < base) :
    (extractByteN base w acc).Nodup ∧
    ∀ v : Nat, v ∈ extractByteN base w acc ↔
      (v ∈ acc ∨ (base ≤ v ∧ v < base + 8 ∧ w.testBit (v - base) = true)) := by
  unfold extractByteN
  have hb7 : ((w &&& 128) != 0) = w.testBit 7 := land_pow2_ne_zero w 7
  have hb6 : ((w &&& 64) != 0) = w.testBit 6 := land_pow2_ne_zero w 6
  have hb5 : ((w &&& 32) != 0) = w.testBit 5 := land_pow2_ne_zero w 5
  have hb4 : ((w &&& 16) != 0) = w.testBit 4 := land_pow2_ne_zero w 4
  have hb3 : ((w &&& 8) != 0) = w.testBit 3 := land_pow2_ne_zero w 3
  have hb2 : ((w &&& 4) != 0) = w.testBit 2 := land_pow2_ne_zero w 2
  have hb1 : ((w &&& 2) != 0) = w.testBit 1 := land_pow2_ne_zero w 1
  have hb0 : ((w &&& 1) != 0) = w.testBit 0 := land_pow2_ne_zero w 0
  rw [hb7, hb6, hb5, hb4, hb3, hb2, hb1, hb0]
  have s7 := cons_if_nodup_mem (w.testBit 7) (base + 7) acc hnd (fun h => by have := hdisj _ h; omega)
  set a7 := if w.testBit 7 then (base + 7) :: acc else acc
  have s6 := cons_if_nodup_mem (w.testBit 6) (base + 6) a7 s7.1 (fun h => by
    rw [s7.2] at h; rcases h with h | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  set a6 := if w.testBit 6 then (base + 6) :: a7 else a7
  have s5 := cons_if_nodup_mem (w.testBit 5) (base + 5) a6 s6.1 (fun h => by
    rw [s6.2, s7.2] at h; rcases h with (h | ⟨h, _⟩) | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  set a5 := if w.testBit 5 then (base + 5) :: a6 else a6
  have s4 := cons_if_nodup_mem (w.testBit 4) (base + 4) a5 s5.1 (fun h => by
    rw [s5.2, s6.2, s7.2] at h; rcases h with ((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
    · have := hdisj _ h; omega
    · omega
    · omega
    · omega)
  set a4 := if w.testBit 4 then (base + 4) :: a5 else a5
  have s3 := cons_if_nodup_mem (w.testBit 3) (base + 3) a4 s4.1 (fun h => by
    rw [s4.2, s5.2, s6.2, s7.2] at h
    rcases h with (((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  set a3 := if w.testBit 3 then (base + 3) :: a4 else a4
  have s2 := cons_if_nodup_mem (w.testBit 2) (base + 2) a3 s3.1 (fun h => by
    rw [s3.2, s4.2, s5.2, s6.2, s7.2] at h
    rcases h with ((((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  set a2 := if w.testBit 2 then (base + 2) :: a3 else a3
  have s1 := cons_if_nodup_mem (w.testBit 1) (base + 1) a2 s2.1 (fun h => by
    rw [s2.2, s3.2, s4.2, s5.2, s6.2, s7.2] at h
    rcases h with (((((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  set a1 := if w.testBit 1 then (base + 1) :: a2 else a2
  have s0 := cons_if_nodup_mem (w.testBit 0) base a1 s1.1 (fun h => by
    rw [s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, s7.2] at h
    rcases h with ((((((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> try omega
    have := hdisj _ h; omega)
  refine ⟨s0.1, fun v => ?_⟩
  rw [s0.2, s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, s7.2]
  constructor
  · intro h
    rcases h with (((((((h | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩
    · exact Or.inl h
    all_goals (right; refine ⟨by omega, by omega, ?_⟩; simpa using hb)
  · rintro (h | ⟨h1, h2, hb⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
    · have hd : v - base = 0 ∨ v - base = 1 ∨ v - base = 2 ∨ v - base = 3 ∨
                v - base = 4 ∨ v - base = 5 ∨ v - base = 6 ∨ v - base = 7 := by omega
      rcases hd with hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd] at hb
      · exact Or.inr ⟨by omega, hb⟩
      · exact Or.inl (Or.inr ⟨by omega, hb⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hb⟩)))))))

private lemma extractChunk64N_go_nodup_mem (base k : Nat) (hk : k ≤ 8) (cur : Nat)
    (acc : List Nat) (hnd : acc.Nodup) (hdisj : ∀ v ∈ acc, v < base + (8 - k) * 8) :
    (extractChunk64N.go base k cur acc).Nodup ∧
    ∀ v : Nat, v ∈ extractChunk64N.go base k cur acc ↔
      (v ∈ acc ∨ (base + (8 - k) * 8 ≤ v ∧ v < base + 64 ∧ cur.testBit (v - (base + (8 - k) * 8)) = true)) := by
  induction k generalizing cur acc with
  | zero =>
    refine ⟨hnd, fun v => ?_⟩
    unfold extractChunk64N.go
    constructor
    · intro hv; exact Or.inl hv
    · rintro (hv | ⟨h1, h2, _⟩); exact hv; omega
  | succ k' ih =>
    unfold extractChunk64N.go
    simp only [bindNat_eq]
    by_cases hcur : cur == 0
    · rw [if_pos hcur]
      have hcz : cur = 0 := beq_iff_eq.mp hcur
      subst hcz
      refine ⟨hnd, fun v => ?_⟩
      constructor
      · intro hv; exact Or.inl hv
      · rintro (hv | ⟨_, _, hbit⟩); exact hv; simp at hbit
    · rw [if_neg hcur]
      set b := cur &&& 255
      set pos := base + (7 - k') * 8
      have hpos : pos = base + (8 - (k' + 1)) * 8 := by omega
      have hpos_next : base + (8 - k') * 8 = pos + 8 := by omega
      have hbyte_test : ∀ r < 8, b.testBit r = cur.testBit r := by
        intro r hr
        dsimp [b]
        rw [Nat.testBit_and, show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simp [hr]
      have hstep : (if b == 0 then acc else extractByteN pos b acc).Nodup ∧
          ∀ v : Nat, v ∈ (if b == 0 then acc else extractByteN pos b acc) ↔
            (v ∈ acc ∨ (pos ≤ v ∧ v < pos + 8 ∧ cur.testBit (v - pos) = true)) := by
        by_cases hb0 : b == 0
        · rw [if_pos hb0]
          have hbz : b = 0 := beq_iff_eq.mp hb0
          refine ⟨hnd, fun v => ?_⟩
          constructor
          · intro hv; exact Or.inl hv
          · rintro (hv | ⟨h1, h2, hbit⟩); exact hv
            have := hbyte_test (v - pos) (by omega)
            rw [hbz, Nat.zero_testBit] at this; rw [← this] at hbit; simp at hbit
        · rw [if_neg hb0]
          have hbe := extractByteN_nodup_mem pos b acc hnd (fun v hv => by have := hdisj v hv; omega)
          refine ⟨hbe.1, fun v => ?_⟩
          rw [hbe.2]
          constructor
          · rintro (hv | ⟨h1, h2, hbit⟩)
            · exact Or.inl hv
            · right; refine ⟨h1, h2, ?_⟩; rwa [← hbyte_test (v - pos) (by omega)]
          · rintro (hv | ⟨h1, h2, hbit⟩)
            · exact Or.inl hv
            · right; refine ⟨h1, h2, ?_⟩; rwa [hbyte_test (v - pos) (by omega)]
      set acc' := if b == 0 then acc else extractByteN pos b acc
      have hdisj' : ∀ v ∈ acc', v < base + (8 - k') * 8 := by
        intro v hv
        rw [hstep.2] at hv
        rcases hv with hv | ⟨_, h2, _⟩
        · have := hdisj v hv; omega
        · omega
      have hrec := ih (by omega) (cur >>> 8) acc' hstep.1 hdisj'
      refine ⟨hrec.1, fun v => ?_⟩
      rw [hrec.2, hstep.2]
      constructor
      · rintro ((hv | ⟨h1, h2, hbit⟩) | ⟨h1, h2, hbit⟩)
        · exact Or.inl hv
        · right; refine ⟨by omega, by omega, ?_⟩; rwa [hpos] at hbit
        · right; refine ⟨by omega, h2, ?_⟩
          rw [Nat.testBit_shiftRight] at hbit
          have heq : 8 + (v - (base + (8 - k') * 8)) = v - (base + (8 - (k' + 1)) * 8) := by omega
          rwa [heq] at hbit
      · rintro (hv | ⟨h1, h2, hbit⟩)
        · exact Or.inl (Or.inl hv)
        · by_cases hlt : v < pos + 8
          · exact Or.inl (Or.inr ⟨by omega, hlt, by rwa [← hpos] at hbit⟩)
          · right; refine ⟨by omega, h2, ?_⟩
            rw [Nat.testBit_shiftRight]
            have heq : 8 + (v - (base + (8 - k') * 8)) = v - (base + (8 - (k' + 1)) * 8) := by omega
            rwa [heq]

private lemma extractMask2048N_go_nodup_mem (blk : Nat) (hblk : blk ≤ 32) (cur : Nat)
    (acc : List Nat) (hnd : acc.Nodup) (hdisj : ∀ v ∈ acc, v < (32 - blk) * 64) :
    (extractMask2048N.go blk cur acc).Nodup ∧
    ∀ v : Nat, v ∈ extractMask2048N.go blk cur acc ↔
      (v ∈ acc ∨ ((32 - blk) * 64 ≤ v ∧ v < 2048 ∧ cur.testBit (v - (32 - blk) * 64) = true)) := by
  induction blk generalizing cur acc with
  | zero =>
    refine ⟨hnd, fun v => ?_⟩
    unfold extractMask2048N.go
    constructor
    · intro hv; exact Or.inl hv
    · rintro (hv | ⟨h1, h2, _⟩); exact hv; omega
  | succ b' ih =>
    unfold extractMask2048N.go
    simp only [bindNat_eq]
    by_cases hcur : cur == 0
    · rw [if_pos hcur]
      have hcz : cur = 0 := beq_iff_eq.mp hcur
      subst hcz
      refine ⟨hnd, fun v => ?_⟩
      constructor
      · intro hv; exact Or.inl hv
      · rintro (hv | ⟨_, _, hbit⟩); exact hv; simp at hbit
    · rw [if_neg hcur]
      set w := cur &&& 0xffffffffffffffff
      set pos := (31 - b') * 64
      have hpos : pos = (32 - (b' + 1)) * 64 := by omega
      have hpos_next : (32 - b') * 64 = pos + 64 := by omega
      have hw_test : ∀ r < 64, w.testBit r = cur.testBit r := by
        intro r hr
        dsimp [w]
        rw [Nat.testBit_and, show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 by norm_num,
            Nat.testBit_two_pow_sub_one]
        simp [hr]
      have hstep : (if w == 0 then acc else extractChunk64N pos w acc).Nodup ∧
          ∀ v : Nat, v ∈ (if w == 0 then acc else extractChunk64N pos w acc) ↔
            (v ∈ acc ∨ (pos ≤ v ∧ v < pos + 64 ∧ cur.testBit (v - pos) = true)) := by
        by_cases hw0 : w == 0
        · rw [if_pos hw0]
          have hwz : w = 0 := beq_iff_eq.mp hw0
          refine ⟨hnd, fun v => ?_⟩
          constructor
          · intro hv; exact Or.inl hv
          · rintro (hv | ⟨h1, h2, hbit⟩); exact hv
            have := hw_test (v - pos) (by omega)
            rw [hwz, Nat.zero_testBit] at this; rw [← this] at hbit; simp at hbit
        · rw [if_neg hw0]
          have hch := extractChunk64N_go_nodup_mem pos 8 (le_refl 8) w acc hnd
            (fun v hv => by have := hdisj v hv; omega)
          refine ⟨hch.1, fun v => ?_⟩
          have hmem := hch.2 v
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hmem
          unfold extractChunk64N
          rw [hmem]
          constructor
          · rintro (hv | ⟨h1, h2, hbit⟩)
            · exact Or.inl hv
            · right; refine ⟨h1, h2, ?_⟩; rwa [← hw_test (v - pos) (by omega)]
          · rintro (hv | ⟨h1, h2, hbit⟩)
            · exact Or.inl hv
            · right; refine ⟨h1, h2, ?_⟩; rwa [hw_test (v - pos) (by omega)]
      set acc' := if w == 0 then acc else extractChunk64N pos w acc
      have hdisj' : ∀ v ∈ acc', v < (32 - b') * 64 := by
        intro v hv
        rw [hstep.2] at hv
        rcases hv with hv | ⟨_, h2, _⟩
        · have := hdisj v hv; omega
        · omega
      have hrec := ih (by omega) (cur >>> 64) acc' hstep.1 hdisj'
      refine ⟨hrec.1, fun v => ?_⟩
      rw [hrec.2, hstep.2]
      constructor
      · rintro ((hv | ⟨h1, h2, hbit⟩) | ⟨h1, h2, hbit⟩)
        · exact Or.inl hv
        · right; refine ⟨by omega, by omega, ?_⟩; rwa [hpos] at hbit
        · right; refine ⟨by omega, h2, ?_⟩
          rw [Nat.testBit_shiftRight] at hbit
          have heq : 64 + (v - (32 - b') * 64) = v - (32 - (b' + 1)) * 64 := by omega
          rwa [heq] at hbit
      · rintro (hv | ⟨h1, h2, hbit⟩)
        · exact Or.inl (Or.inl hv)
        · by_cases hlt : v < pos + 64
          · exact Or.inl (Or.inr ⟨by omega, hlt, by rwa [← hpos] at hbit⟩)
          · right; refine ⟨by omega, h2, ?_⟩
            rw [Nat.testBit_shiftRight]
            have heq : 64 + (v - (32 - b') * 64) = v - (32 - (b' + 1)) * 64 := by omega
            rwa [heq]

lemma extractMask2048N_nodup (m : Nat) : (extractMask2048N m).Nodup :=
  (extractMask2048N_go_nodup_mem 32 (le_refl 32) m [] List.nodup_nil (by simp)).1

lemma mem_extractMask2048N (m v : Nat) :
    v ∈ extractMask2048N m ↔ v < 2048 ∧ m.testBit v = true := by
  have h := (extractMask2048N_go_nodup_mem 32 (le_refl 32) m [] List.nodup_nil (by simp)).2 v
  simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_le, true_and, Nat.sub_zero,
             List.not_mem_nil, false_or] at h
  exact h

/-- Summation over `extractMask2048N m` equals the filtered `Finset.sum` over `Fin 2048`. -/
lemma sum_extractMask2048N (m : Nat) (f : Nat → Nat) :
    ((extractMask2048N m).map f).sum =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 2048 => m.testBit v.val), f v.val := by
  have hnd := extractMask2048N_nodup m
  rw [← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_nbij (fun v : Fin 2048 => v.val) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    rw [List.mem_toFinset, mem_extractMask2048N]
    exact ⟨v.isLt, hv.2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro u hu
    rw [Finset.mem_coe, List.mem_toFinset, mem_extractMask2048N] at hu
    exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  · intro _ _; rfl

end RamseyK7
