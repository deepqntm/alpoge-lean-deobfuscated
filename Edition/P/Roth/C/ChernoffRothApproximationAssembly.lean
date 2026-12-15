/- Reading edition
Assembles the Roth-type approximation bound from the Chernoff admissibility input. It proves
elementary log and rpow estimates, reduces rationals to coprime form, gets a lower bound for
|alpha - x/y| from the log bound on coprime binary-form values plus a Liouville fallback, and
checks that the Chernoff dimension parameter is admissible, giving
ChernoffImpliesRothApproximation.
-/

import P.Roth.R.RothParameterStatements
import P.Roth.L.LiouvilleLowerBoundForm

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

theorem log_degree_height_factor_le {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdBoundAux : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLPos : 0 < L := by linarith
  have hLSuccPos : 0 < L + 1 := by linarith
  have hLogNonneg : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLogDLe : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdPos
  have hLogTwoLe : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogSuccLe : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log hLSuccPos h2
    rw [Real.log_mul two_ne_zero hLPos.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos hdPos hLPos).ne' (pow_ne_zero _ hLSuccPos.ne'),
    Real.log_mul hdPos.ne' hLPos.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hLogSuccLe hdPos.le, mul_le_mul_of_nonneg_right hdBoundAux hLogNonneg]

theorem exists_coprime_reduced_fraction (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, hCoprimeRed, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hDenPos : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', hDenPos, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hCoprimeRed, ?_⟩
  · nlinarith
  · have hgNeZero : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast hDenPos.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem rpow_le_of_log_mul_le {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem rpow_lt_of_log_mul_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem rothTypeBound_of_largeHeight_lower_bound {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hLargeHeight : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (univariateCoeffL1Norm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) < |α - x /
            y|) :
    RothTypeApproximationBound d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy hClose
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y ≠ 0 :=
      WeightedRothBounds.evalBinaryPoly_homogenizeIntPoly_ne_zero hfd hd hirr x y hy.ne'
  have hOneLeNorm : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.binaryPolyCoeffL1Norm_homogenizeIntPoly d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hLogNonneg : 0 ≤ Real.log (univariateCoeffL1Norm f) := Real.log_nonneg hOneLeNorm
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set logHeight := 1 + Real.log (univariateCoeffL1Norm f) with hLogHeightDef
  have hOneLeLogHeight : 1 ≤ logHeight := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have hOneLeT : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have heMulT : e * T = 1 := by
    rw [he]
    field_simp
  have hCLogNonneg : 0 ≤ C * logHeight := mul_nonneg hC (by linarith)
  have hLogYLarge : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * logHeight ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) hCLogNonneg]
  have hELogYLarge : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * logHeight ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hLogYLarge he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * logHeight
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * logHeight) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * logHeight) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * logHeight * (e * T) by ring, heMulT, mul_one]
      _ ≤ e * Real.log y := this
  have hLogYNonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have hKPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hLogFactorBound : Real.log ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) ≤ 2 * d * logHeight :=
    log_degree_height_factor_le (by omega) hOneLeNorm
  obtain ⟨x', y', hDenPos, hyRedLe, hCoprimeRed, heq⟩ := exists_coprime_reduced_fraction x hy
  have hyRedPos : (0 : ℝ) < y' := by exact_mod_cast hDenPos
  have hOneLeYRed : (1 : ℝ) ≤ y' := by exact_mod_cast hDenPos
  have hLogYRedLe : Real.log y' ≤ Real.log y := Real.log_le_log hyRedPos (by exact_mod_cast hyRedLe)
  have hLogYRedNonneg : 0 ≤ Real.log y' := Real.log_nonneg hOneLeYRed
  rw [heq] at h1 ⊢
  by_cases hLargeCase : 3 ≤ d ∧ C * logHeight ≤ Real.log y'
  · have hR := hLargeHeight hLargeCase.1 f hfd hirr α hα x' y' hDenPos hCoprimeRed h1 hLargeCase.2
    refine lt_of_le_of_lt ?_ hR
    have hTargetPos : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) := by
      positivity
    apply rpow_le_of_log_mul_le hyPos hTargetPos
    rw [Real.log_div (Real.rpow_pos_of_pos hyRedPos _).ne' hKPos.ne', Real.log_rpow hyRedPos]
    have hExpRewrite : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [hExpRewrite]
    have hK' : Real.log ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ logHeight)]
    linarith [mul_le_mul_of_nonneg_left hLogYRedLe (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := liouville_lower_bound_abs_sub hfd hd hirr hα hDenPos h1
    refine lt_of_lt_of_le ?_ hL
    have hTargetPos : 0 < 1 / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply rpow_lt_of_log_mul_lt hyPos hTargetPos
    rw [one_div, Real.log_inv, Real.log_mul hKPos.ne' (pow_pos hyRedPos d).ne', Real.log_pow]
    by_cases hdThree : 3 ≤ d
    · have hlt : Real.log y' < C * logHeight := by
        by_contra hc
        exact hLargeCase ⟨hdThree, not_lt.mp hc⟩
      have hdNonneg : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * logHeight) := mul_lt_mul_of_pos_left hlt hdNonneg
      have hB : (d : ℝ) * (C * logHeight) + 2 * d * logHeight ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have hTMono : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left hOneLeT (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) hCLogNonneg,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ logHeight)]
      have hELogYNonneg : 0 ≤ e * Real.log y := mul_nonneg he0.le hLogYNonneg
      linarith
    · have hdEqTwo : d = 2 := by omega
      subst hdEqTwo
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at hELogYLarge hLogFactorBound hA ⊢
      linarith

theorem approx_lower_bound_of_coprimeFormValueLogBound {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : CoprimeFormValueLogBoundFamily adm C)
    {d t : ℕ} (hK : adm (chernoffDimensionParameter d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) : ℝ) * (1 + Real.log (univariateCoeffL1Norm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) < |α - x / y|
        := by
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hOneLeTSucc : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hdThree : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hChernoffParamEq : 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((chernoffStepParameter t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold chernoffStepParameter; push_cast; ring]
  have hInvTwelveLe : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hDeltaLe : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hExpGap : 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [hChernoffParamEq]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [hChernoffParamEq]
    field_simp
    ring
  have hn : 2 ≤ chernoffDimensionParameter d t := by
    unfold chernoffDimensionParameter
    omega
  have hF0 : evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y ≠ 0 :=
      WeightedRothBounds.evalBinaryPoly_homogenizeIntPoly_ne_zero hfd (by omega) hirr x y
      hy.ne'
  have hOneLeNorm : 1 ≤ univariateCoeffL1Norm f := by
    rw [← WeightedRothBounds.binaryPolyCoeffL1Norm_homogenizeIntPoly d f]
    apply WeightedRothBounds.one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hM : (y : ℝ) ≤ binaryPointSupNorm x y := by
    unfold binaryPointSupNorm
    rw [abs_of_pos hyPos]
    exact le_max_right _ _
  have hMp : 0 < binaryPointSupNorm x y := lt_of_lt_of_le hyPos hM
  have hFormLogBound : (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) : ℝ) * (1 + Real.log (binaryPolyCoeffL1Norm (WeightedRothBounds.homogenizeIntPoly
      d f))) ≤
      Real.log (binaryPointSupNorm x y) := by
    rw [WeightedRothBounds.binaryPolyCoeffL1Norm_homogenizeIntPoly]
    exact hY.trans (Real.log_le_log hyPos hM)
  have hFormLower := hC (chernoffDimensionParameter d t) d (chernoffStepParameter t) hn hd _ hK hExpGap (WeightedRothBounds.homogenizeIntPoly d f)
    ⟨WeightedRothBounds.homogenizeIntPoly_isHomogeneous hfd.le,
        WeightedRothBounds.squarefree_map_rat_homogenizeIntPoly hfd hirr⟩ x y hxy hF0 hFormLogBound
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((chernoffStepParameter t : ℕ) : ℝ) + 1) with hEDef
  have hENonneg : 0 ≤ E := by
    rw [hEDef]
    linarith
  have hFormAbsPos : (0 : ℝ) < |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have hNormPowLt : binaryPointSupNorm x y ^ E < |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hFormAbsPos]
    apply Real.exp_lt_exp.mpr
    linarith [hFormLower]
  have hYPowLt : (y : ℝ) ^ E < |((evalBinaryPoly (WeightedRothBounds.homogenizeIntPoly d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hyPos.le hM hENonneg) hNormPowLt
  have hUpperBound := abs_evalBinaryPoly_homogenizeIntPoly_le hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hyPos, ← hsum, hEDef]
    congr 1
    ring
  have hdPos : (0 : ℝ) < d := by linarith
  have hKPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d := by
    have : (0 : ℝ) < univariateCoeffL1Norm f + 1 := by linarith
    have : (0 : ℝ) < univariateCoeffL1Norm f := by linarith
    positivity
  rw [div_lt_iff₀ hKPos]
  have hMulLt : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le hYPowLt hUpperBound
  have := lt_of_mul_lt_mul_left hMulLt (pow_nonneg hyPos.le d)
  linarith


theorem thueSiegelAdmissibleChernoff_dimensionParameter {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : ThueSiegelAdmissibleChernoff (chernoffDimensionParameter d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold ThueSiegelAdmissibleChernoff
  have hOneLeT : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hTSuccNe : (t : ℝ) + 1 ≠ 0 := by linarith
  have hDeltaPos : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hDeltaLeFiveSixths : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hDeltaPos hDeltaLeFiveSixths ⊢
  have hTwoDeltaNe : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hOneSubXNonneg : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hOneLeScaledX : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have hScaledXEq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [hScaledXEq, le_div_iff₀ (by positivity)]
    nlinarith
  have hOneSubLeExp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hExpNegOneLe : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hCastExponent : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hPowLeHalf : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ hOneSubXNonneg hOneSubLeExp _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hCastExponent]; linarith)
      _ ≤ 1 / 2 := hExpNegOneLe
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : chernoffDimensionParameter d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold chernoffDimensionParameter
    ring
  have hpn : (1 - x) ^ chernoffDimensionParameter d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ chernoffDimensionParameter d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hOneSubXNonneg (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hOneSubXNonneg _) hPowLeHalf _
  have hdBoundAux : (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * (1 - x) ^ chernoffDimensionParameter d t)
      = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * ((d : ℝ) * (1 - x) ^ chernoffDimensionParameter d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t * 1 := mul_le_mul_of_nonneg_left hdBoundAux (by positivity)
    _ = ((2 + δ) ^ 2) ^ chernoffDimensionParameter d t := mul_one _

theorem chernoffImpliesRothApproximation_holds : ChernoffImpliesRothApproximation := by
  intro C hC d t hd
  have h := rothTypeBound_of_largeHeight_lower_bound (t := t) hd (C := (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun hdThree _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      approx_lower_bound_of_coprimeFormValueLogBound (adm := ThueSiegelAdmissibleChernoff) hC (thueSiegelAdmissibleChernoff_dimensionParameter (by omega) t) hdThree hfd hirr hα hy hxy h1 hY)
  unfold rothConstantFromChernoff
  push_cast
  exact h

end ArithBounds.RothTheorem2
