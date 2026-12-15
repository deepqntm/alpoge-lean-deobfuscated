/- Reading edition
Proves that exponential Roth parameters exist: from n, d, t and kappa with d*(4(kappa-1))^n <=
kappa^(2n), it builds explicit choices K, h, e, t0, nu and lambda = kappa - 2 that satisfy the
Roth and auxiliary parameter conditions. A helper lemma turns the power bound into 2 kappa^2 <=
3 n (kappa-2)^2, using Bernoulli's inequality. A second helper uses that to prove the main
strict power inequality d*(e + lambda nu + 2(2+lambda))^(2n) < (1+lambda)^n e^(2n).
-/

import P.Roth.E.EffectiveRothParameterReduction

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues

private theorem rothKappaSqBoundOfPowBound {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (hKappaTwo : 2 ≤ κ)
    (hKappaPow : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have hKappaPos : 0 < κ := by linarith
  have hKappaSqPos : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with hADef
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [hADef]
    field_simp
    ring
  have hALeOne : a ≤ 1 := by
    rw [hADef, div_le_one hKappaSqPos]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have hPowRel : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [hPowRel, mul_div_assoc', div_le_one (by positivity)]
    exact hKappaPow
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have hNaKappaSq : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [hADef]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna hKappaSqPos.le]

private theorem rothMainPowerInequality {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hKappaTwo : 2 ≤ κ)
    (hKappaLtD : κ < d) (hKappaPow : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (hKappaNuLe : κ * ν ≤ (1 - η) * e) (hKappaEtaE : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have hKappaPos : 0 < κ := by linarith
  have hNLowerReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := rothKappaSqBoundOfPowBound hd hKappaTwo hKappaPow
  set lam : ℝ := κ - 2 with hLamDef
  have hLamNonneg : 0 ≤ lam := by linarith
  have hLamPos : 0 < lam := by
    rcases hLamNonneg.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have hCubeBound : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have hScaledLt : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left hKappaNuLe hLamNonneg
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← hKappaEtaE]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 hKappaPos.le
    have h4 : 2 + lam = κ := by rw [hLamDef]; ring
    rw [h4]
    nlinarith
  have hScaledNonneg : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have hSqLt : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ hScaledLt hScaledNonneg two_ne_zero
  have hPowRel : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ hSqLt (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [hLamDef]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at hPowRel
  have hdNonneg : 0 < d := by linarith
  have hKappaPowPos : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have hMulLt : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left hPowRel hdNonneg
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right hKappaPow hB
  exact lt_of_mul_lt_mul_left hMulLt hKappaPowPos.le

theorem exponentialRothParametersExistProof : ExponentialRothParametersExist := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨hKappaTwo, hKappaPow⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hBetaDef
  set e : ℕ := rothBaseParameter n d t with he
  set K : ℕ := rothDegreeCorrection n d t with hK
  set h : ℕ := polynomialHTwoBound n d t with hh
  set k : ℕ := polynomialRothIndexBound n d t with hk
  have hBaseDef : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hCorrDef : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHeightDef : h = polynomialCertificateDegreeBound (2 * (n - 1)) e + K + 4 * n := rfl
  have hIndexDef : k = 6 * h + e + 8 * (d + 2) := rfl
  have hBaseSixtyFour : 64 * d ^ 2 ≤ e := by
    rw [hBaseDef]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hDSqNine : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hBaseFour : 4 ≤ e := by omega
  have hCubeBound : (2 * d) ^ 3 ≤ K := by
    have hEightD : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hEightD
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hBaseSixtyFour)
      _ = K := hCorrDef.symm
  have hNDSix : 6 ≤ n * d := le_trans (by norm_num) (Nat.mul_le_mul hn hd)
  have hTNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hTSuccPos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hBetaPos : 0 < β := by rw [hBetaDef]; positivity
  have hNLowerReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdNonneg : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hNDSixReal : (6 : ℝ) ≤ n * d := by exact_mod_cast hNDSix
  have hKappaPos : 0 < κ := by linarith
  have hKappaBetaLeD : κ + β ≤ d := by linarith
  have hKappaLeD : κ ≤ d := by linarith
  have hKappaLtD : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [hBaseDef]; push_cast; ring
  have hBasePos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hBaseFour
    linarith
  have hBetaBase : β * e = 32 * n * d ^ 2 := by
    rw [heR, hBetaDef, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self hTSuccPos.ne', mul_one]
  set η : ℝ := β / (4 * κ) with hEtaDef
  have hFourKappaEta : 4 * κ * η = β := by
    rw [hEtaDef, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hKappaPos).ne'
  have hEtaPos : 0 < η := div_pos hBetaPos (by linarith)
  have hEightEtaLeOne : 8 * η ≤ 1 := by
    have hBetaLeOne : β ≤ 1 := by
      have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
      rw [div_one] at this
      exact this
    linarith [mul_le_mul_of_nonneg_right hKappaTwo hEtaPos.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg hBetaPos.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with hXDef
  have hKappaX : κ * x = (1 - η) * (e : ℝ) := by
    rw [hXDef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hKappaPos.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hBasePos.le) hKappaPos.le
  have hKappaMulLe : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right hKappaLeD (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [hBetaBase]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq hBasePos.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hKappaX
  have hBasePlusLe : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hKappaMulLe hKappaPos
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans hBasePlusLe (mul_le_mul_of_nonneg_right hKappaBetaLeD hx0)
  have hSixteenNLeX : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with hNuDef
  have hNuLeX : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have hXLtNuSucc : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNuLower : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν + 1 - 4 * n with hTZeroDef
  have hTZeroAdd : t₀ + 4 * n = ν + 1 := by omega
  have hTZeroAddReal : (t₀ : ℝ) + 4 * n = ν + 1 := by exact_mod_cast hTZeroAdd
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left hNuLeX hKappaPos.le
  have hTwoNuReal : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right hKappaTwo (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν),
        mul_nonneg hEtaPos.le hBasePos.le]
  have hTwoNuLe : 2 * ν ≤ e := by exact_mod_cast hTwoNuReal
  have hTZeroLeBase : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d hTZeroLeBase
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hCorrDef.symm
  have hDTZeroReal : (d : ℝ) * t₀ ≤ K := by exact_mod_cast hdt
  have hTZeroNonneg : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  have hIndexLower : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hIndexPos : (0 : ℝ) < k := by linarith
  have hRatioLeOne : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hIndexPos]
    linarith
  have hKappaEtaE : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * hFourKappaEta + (1 / 4 : ℝ) * hBetaBase
  have hMainIneq := rothMainPowerInequality (n := n) (d := (d : ℝ)) (by omega) hdNonneg hKappaTwo hKappaLtD hKappaPow hBasePos
    (Nat.cast_nonneg ν) (by linarith) hKappaEtaE
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, hMainIneq⟩
  · unfold RothParameterConditions
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hKappaBetaLeD hTZeroNonneg]
    · have hScaledTZero : (κ + β) * (x - 5 * n) ≤ (κ + β) * ((t₀ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hKappaBetaLeD (by positivity : (0 : ℝ) ≤ 5 * n)]
  · unfold AuxiliaryParameterConditions
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end ArithBounds.RothTheorem2
