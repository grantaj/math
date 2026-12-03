import New.Data.Different
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Cubic splitting at two primes with equal quadratic readings

For the admissible pair `(N₀, d) = (18480, 9239)`, take `p = 18481` and
`p' = p + 23 * d * N₀ = 3926963041`. Both primes pass the progression filter.
They agree modulo `N₀`, `d`, and `23`, the absolute discriminant of
`T³ - T - 1`. The coefficient `lambdaClass d N₀` vanishes at both primes.
The cubic has zero roots at the first prime and three at the second.
With the same progression modulus and the admissible auxiliary prime `46199`,
the two prime weights are `0` and `2 * log p'`.

From `papers/two-scale`, run `lake build +New.Data.Different:olean` and
`lake env lean verification/two_scale/SexticPrimeWeights.lean`.
-/

namespace TwoScale.SexticExample

/-- The smallest progression modulus allowed by the two-scale theorem. -/
def parameters : Parameters where
  N₀ := 18480
  d := 9239
  dvd_N₀ := dvd_rfl
  d_prime := by norm_num1
  d_congr := by decide

local instance : Fact (Nat.Prime 9239) := ⟨parameters.d_prime⟩

-- A Lucas certificate proves primality using the seven prime divisors of p' - 1.
private theorem large_prime : Nat.Prime 3926963041 := by
  apply lucas_primality 3926963041 29 rfl
  intro q hq hd
  have factors : (3926963041 - 1 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 743} := by
    decide +kernel
  have hm := hq.mem_primeFactors hd (by decide)
  simp only [factors, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro h
    have hv := congrArg ZMod.val h
    revert hv
    decide +kernel

local instance : Fact (Nat.Prime 3926963041) := ⟨large_prime⟩

/-- The progression residue, auxiliary residue, cubic discriminant residue,
and the original real coefficient from Grant's smoothed prime sum. -/
noncomputable def reading (p : ℕ) : ℕ × ℕ × ℕ × ℝ :=
  (p % parameters.N₀, p % parameters.d, p % 23, lambdaClass 9239 18480 p)

/-- The signed cubic score is one minus the number of distinct roots. -/
noncomputable def cubicScore (p : ℕ) [NeZero p] : ℤ :=
  1 - ((Finset.univ.filter fun t : ZMod p ↦ t ^ 3 = t + 1).card : ℤ)

/-- A nonzero square at the auxiliary prime contributes zero for every
progression modulus, independently of the progression filter. -/
theorem lambdaClass_zero_of_square {d n : ℕ} [Fact d.Prime] (M : ℕ)
    (hn : (n : ZMod d) ≠ 0) (hs : IsSquare (n : ZMod d)) : lambdaClass d M n = 0 := by
  have hχ := (chiK_eq_legendreSym d n).trans ((legendreSym.eq_one_iff' d hn).2 hs)
  simp [lambdaClass, hχ]

private theorem weight_at_three (p : ℕ) (hp : (p : ZMod 9239) = 3) :
    lambdaClass 9239 18480 p = 0 := by
  apply lambdaClass_zero_of_square
  · rw [hp]
    exact fun h ↦ absurd (congrArg ZMod.val h) (by decide : (3 : ℕ) ≠ 0)
  · rw [hp]
    exact ⟨2145, rfl⟩

/-- Both primes pass the progression filter. The common auxiliary residue 3
is a square, so the full coefficient vanishes at each prime. -/
theorem equal_readings :
    reading 18481 = (1, 3, 12, 0) ∧ reading 3926963041 = (1, 3, 12, 0) := by
  constructor <;> unfold reading
  · rw [weight_at_three 18481 rfl]
    rfl
  · rw [weight_at_three 3926963041 rfl]
    rfl

-- Since 136² ≥ 18481, these short rows cover every residue.
private theorem no_small_root (t : ZMod 18481) : t ^ 3 ≠ t + 1 := by
  let misses (n : ℕ) := n ^ 3 % 18481 != (n + 1) % 18481
  have h : (List.range 136).all (fun i ↦ (List.range 136).all
      (fun j ↦ misses (136 * i + j))) = true := by
    decide +kernel
  have ht := ZMod.val_lt t
  have hr := List.all_eq_true.mp h (t.val / 136) (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hr (t.val % 136) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at hc
  intro he
  have he' : ((t.val ^ 3 : ℕ) : ZMod 18481) = ((t.val + 1 : ℕ) : ZMod 18481) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using he
  have hv := congrArg ZMod.val he'
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  simp [misses, hv] at hc

private theorem large_roots (t : ZMod 3926963041) :
    t ^ 3 = t + 1 ↔ t = 843805954 ∨ t = 1519781586 ∨ t = 1563375501 := by
  have h : t ^ 3 - (t + 1) = (t - 843805954) * (t - 1519781586) * (t - 1563375501) := by
    ring_nf
    reduce_mod_char
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, mul_eq_zero]
  simp only [sub_eq_zero, or_assoc]

/-- The same quadratic input gives opposite normalized sextic coefficients. -/
theorem opposite_scores : cubicScore 18481 = 1 ∧ cubicScore 3926963041 = -2 := by
  have hs : (Finset.univ.filter fun t : ZMod 18481 ↦ t ^ 3 = t + 1) = ∅ := by
    ext t
    simp [no_small_root]
  have hl : (Finset.univ.filter fun t : ZMod 3926963041 ↦ t ^ 3 = t + 1) =
      {843805954, 1519781586, 1563375501} := by
    ext t
    simp [large_roots]
  constructor
  · simp [cubicScore, hs]
  · unfold cubicScore
    have hc : ({843805954, 1519781586, 1563375501} : Finset (ZMod 3926963041)).card = 3 := by
      apply Finset.card_triple_eq_three_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      all_goals
        intro h
        have hv := congrArg ZMod.val h
        revert hv
        decide
    rw [hl, hc]
    norm_num

/-- Even restricted to primes in the progression, the three residues and
the exact quadratic weight cannot determine the signed cubic score. -/
theorem no_score_from_reading :
    ¬ ∃ f : (ℕ × ℕ × ℕ × ℝ) → ℤ, ∀ (p : ℕ) [NeZero p], p.Prime →
      p % parameters.N₀ = 1 → f (reading p) = cubicScore p := by
  rintro ⟨f, hf⟩
  have h₁ := hf 18481 (by norm_num1) (by decide)
  have h₂ := hf 3926963041 large_prime (by decide)
  rw [equal_readings.1, opposite_scores.1] at h₁
  rw [equal_readings.2, opposite_scores.2] at h₂
  omega

/-- A second admissible auxiliary prime for the same progression. -/
def secondParameters : Parameters where
  N₀ := 18480
  d := 46199
  dvd_N₀ := dvd_rfl
  d_prime := by norm_num1
  d_congr := by decide

local instance : Fact (Nat.Prime 46199) := ⟨secondParameters.d_prime⟩

/-- Changing only the auxiliary prime distinguishes these two primes. -/
theorem weights_at_second_auxiliary : lambdaClass 46199 18480 18481 = 0 ∧
    lambdaClass 46199 18480 3926963041 = 2 * Real.log 3926963041 := by
  have h₁ : legendreSym 46199 (18481 : ℕ) = 1 := by norm_num1
  have h₂ : legendreSym 46199 (3926963041 : ℕ) = -1 := by norm_num1
  constructor
  · rw [lambdaClass, chiK_eq_legendreSym, h₁]
    norm_num
  · have hp : ((3926963041 : ℕ) : ZMod 18480) = 1 := rfl
    rw [lambdaClass, chiK_eq_legendreSym, h₂, ArithmeticFunction.vonMangoldt.residueClass,
      Set.indicator_of_mem (show _ ∈ {n : ℕ | (n : ZMod 18480) = 1} from hp),
      ArithmeticFunction.vonMangoldt_apply_prime large_prime]
    norm_num [mul_comm]

#print axioms lambdaClass_zero_of_square
#print axioms equal_readings
#print axioms opposite_scores
#print axioms no_score_from_reading
#print axioms weights_at_second_auxiliary

end TwoScale.SexticExample
