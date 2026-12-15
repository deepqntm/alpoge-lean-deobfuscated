/- Reading edition
Homogenizes an integer polynomial f of degree at most d into a binary form F(x,y) = sum f_i x^i
y^(d-i), proving that F has the same coefficient L1 norm as f, is homogeneous of degree d, is
squarefree over Q when f is irreducible, and does not vanish at integer points with y nonzero
when d >= 2. Together with a Cauchy root bound and a Lipschitz estimate for f on a box, this
shows that a lower bound on values of homogeneous forms implies a Dyson-type approximation
bound |alpha - x/y| > y^(-sqrt(2d) - 2 beta) for algebraic alpha.
-/

import P.Roth.C.CoeffNormLowerBound

section

noncomputable section
namespace ArithBounds.WeightedRothBounds
open ArithmeticCore ArithmeticCore.WeightedFormValues
open MvPolynomial

def homogenizeIntPoly (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def binaryFinSuccEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem homogeneousFormValueBound_mono {d : ℕ} {β C0 C1 C0' C1Big : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ C1Big)
    (hF : HomogeneousFormValueBound d β C0 C1) : HomogeneousFormValueBound d β C0' C1Big := by
  intro F hFhomog hFsqfree x y hxy hlogHeightBound
  apply hF F hFhomog hFsqfree x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [evalBinaryPoly])
  have hL := Real.log_nonneg (one_le_binaryPolyCoeffL1Norm_of_ne_zero hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem evalBinaryPoly_homogenizeIntPoly (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalBinaryPoly (homogenizeIntPoly d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [evalBinaryPoly, homogenizeIntPoly, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem evalBinaryPoly_homogenizeIntPoly_eq_pow_mul_eval {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((evalBinaryPoly (homogenizeIntPoly d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [evalBinaryPoly_homogenizeIntPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hiLeD : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have hpowSplit : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hiLeD]
  rw [hpowSplit, div_pow]
  simp only [eq_intCast]
  field_simp

theorem homogenizeIntPoly_eq_sum_monomial (d : ℕ) (f : Polynomial ℤ) :
    homogenizeIntPoly d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold homogenizeIntPoly
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem coeff_homogenizeIntPoly_single (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (homogenizeIntPoly d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [homogenizeIntPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem binaryPolyCoeffL1Norm_homogenizeIntPoly (d : ℕ) (f : Polynomial ℤ) : binaryPolyCoeffL1Norm (homogenizeIntPoly d f) = univariateCoeffL1Norm f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (homogenizeIntPoly d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, homogenizeIntPoly_eq_sum_monomial, coeff_sum] at hm
    obtain ⟨i, hi, hcoeffNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hcoeffNe
    split_ifs at hcoeffNe with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hcoeffNe
  unfold binaryPolyCoeffL1Norm univariateCoeffL1Norm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_homogenizeIntPoly_single]

theorem homogenizeIntPoly_isHomogeneous {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (homogenizeIntPoly d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hiLeD : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem map_rat_homogenizeIntPoly (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (homogenizeIntPoly d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [homogenizeIntPoly, map_sum]

theorem binaryFinSuccEquiv_C_mul_X_pow_mul_X_pow (a : ℚ) (i j : ℕ) :
    binaryFinSuccEquiv (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : binaryFinSuccEquiv (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : binaryFinSuccEquiv (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : binaryFinSuccEquiv (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := binaryFinSuccEquiv.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [binaryFinSuccEquiv, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem squarefree_map_rat_homogenizeIntPoly {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeIntPoly d f)) := by
  have hfNeZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPdef⟩ : ∃ P, P = binaryFinSuccEquiv
      (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeIntPoly d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [hPdef, map_rat_homogenizeIntPoly, map_sum]
    simp only [binaryFinSuccEquiv_C_mul_X_pow_mul_X_pow]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr hfNeZero
    exact_mod_cast this
  have hPnatDeg : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hPlead : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, hPnatDeg, hPc, Nat.sub_self, pow_zero, mul_one]
  have hPleadUnit : IsUnit P.leadingCoeff := by
    rw [hPlead]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hPevalOne : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hAdef⟩ : ∃ A, A = binaryFinSuccEquiv a := ⟨_, rfl⟩
  have hA : P = A * A * binaryFinSuccEquiv b := by
    rw [hPdef, hb, map_mul, map_mul, hAdef]
  have hAleadUnit : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hPleadUnit
    exact ⟨A.leadingCoeff * (binaryFinSuccEquiv b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(binaryFinSuccEquiv b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← hPevalOne, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hnatDegMap : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hAleadUnit.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← hnatDegMap]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hAunit : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [hAdef] at hAunit
  simpa using hAunit.map binaryFinSuccEquiv.symm

theorem evalBinaryPoly_homogenizeIntPoly_ne_zero {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    evalBinaryPoly (homogenizeIntPoly d f) x y ≠ 0 := by
  intro h0
  have hyRatNe : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := evalBinaryPoly_homogenizeIntPoly_eq_pow_mul_eval (K := ℚ) hd.le x y hyRatNe
  rw [h0, Int.cast_zero] at h
  have hrootRat : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hyRatNe)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hrootRat
  have hnatDegMap : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hnatDegMap] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem eval_map_real_eq_sum_support (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem abs_root_le_univariateCoeffL1Norm {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (hdGeOne : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ univariateCoeffL1Norm f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ univariateCoeffL1Norm f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [eval_map_real_eq_sum_support, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have hiLeD : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ univariateCoeffL1Norm f := by
    unfold univariateCoeffL1Norm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ univariateCoeffL1Norm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem abs_pow_sub_pow_le_2 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hvBound : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := abs_pow_sub_pow_le_2 hR hu hvBound i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have hvPowBound : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvBound i
    have hRpowMulNonneg : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right hRpowMulNonneg hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hvPowBound (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem abs_eval_sub_eval_le_lipschitz {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (hvBound : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * univariateCoeffL1Norm f * R ^ d * |u - v| := by
  rw [eval_map_real_eq_sum_support, eval_map_real_eq_sum_support, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hiLeD : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := abs_pow_sub_pow_le_2 hR hu hvBound i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hiLeD) (pow_le_pow_right₀ hR hiLeD)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * univariateCoeffL1Norm f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold univariateCoeffL1Norm
        ring

theorem dysonApproximationBound_of_homogeneousFormValueBound {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (hbetaUpper : β ≤ d - Real.sqrt (2 * d)) (hC0nonneg : 0 ≤ C0) (hC1nonneg : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : HomogeneousFormValueBound d β C0 C1) :
    DysonApproximationBound d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy hlogHeightBound
  have hfNeZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : evalBinaryPoly (homogenizeIntPoly d f) x y ≠ 0 := evalBinaryPoly_homogenizeIntPoly_ne_zero hfd
      (by omega) hirr x y hy.ne'
  have hLc : binaryPolyCoeffL1Norm (homogenizeIntPoly d f) = univariateCoeffL1Norm f := binaryPolyCoeffL1Norm_homogenizeIntPoly d f
  have hL1geOne : 1 ≤ univariateCoeffL1Norm f := by
    rw [← hLc]
    apply one_le_binaryPolyCoeffL1Norm_of_ne_zero
    intro h
    apply hF0
    rw [h]
    simp [evalBinaryPoly]
  have hlogL1nonneg : 0 ≤ Real.log (univariateCoeffL1Norm f) := Real.log_nonneg hL1geOne
  have hAnonneg : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have hlogYLarge : 4 + A + B * Real.log (univariateCoeffL1Norm f) ≤ Real.log y := by
    nlinarith [mul_nonneg hC1nonneg hlogL1nonneg]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 hlogL1nonneg]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have hevalAlpha : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have halphaBound : |α| ≤ univariateCoeffL1Norm f := abs_root_le_univariateCoeffL1Norm hfd (by omega) hfNeZero hL1geOne hevalAlpha
  have hrR : |(x : ℝ) / y| ≤ univariateCoeffL1Norm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := abs_eval_sub_eval_le_lipschitz hfd (by linarith : (1 : ℝ) ≤ univariateCoeffL1Norm f + 1) hrR
      (by linarith : |α| ≤ univariateCoeffL1Norm f + 1)
  rw [hevalAlpha, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hvBound := evalBinaryPoly_homogenizeIntPoly_eq_pow_mul_eval (K := ℝ) hfd.le x y hY.ne'
  have hformUpper : |((evalBinaryPoly (homogenizeIntPoly d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := by
    rw [hvBound, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have hlogMaxBound : C0 + C1 * Real.log (binaryPolyCoeffL1Norm (homogenizeIntPoly d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 hlogL1nonneg]
  have hformLower := hF (homogenizeIntPoly d f) (homogenizeIntPoly_isHomogeneous hfd.le)
    (squarefree_map_rat_homogenizeIntPoly hfd hirr) x y hF0 hlogMaxBound
  have hrpowMono : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have hL1pos : 0 < univariateCoeffL1Norm f := by linarith
  have hL1succPos : 0 < univariateCoeffL1Norm f + 1 := by linarith
  have hconstPos : 0 < (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d := mul_pos (mul_pos hdPos hL1pos)
      (pow_pos hL1succPos d)
  have hlogDle : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdPos
  have hlogTwoLe : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hlogL1succ : Real.log (univariateCoeffL1Norm f + 1) ≤ 1 + Real.log (univariateCoeffL1Norm f) := by
    have h2 : univariateCoeffL1Norm f + 1 ≤ 2 * univariateCoeffL1Norm f := by linarith
    have := Real.log_le_log hL1succPos h2
    rw [Real.log_mul two_ne_zero hL1pos.ne'] at this
    linarith
  have hlogConstBound : Real.log ((d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (univariateCoeffL1Norm f) := by
    rw [Real.log_mul (mul_pos hdPos hL1pos).ne' (pow_ne_zero _ hL1succPos.ne'),
      Real.log_mul hdPos.ne' hL1pos.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hlogL1succ hdPos.le]
  have hconstLeBetaLog : 2 * d - 1 + (d + 1) * Real.log (univariateCoeffL1Norm f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left hlogYLarge hβ.le, mul_nonneg (sub_nonneg.mpr hB) hlogL1nonneg,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) hlogL1nonneg]
  have key : (d : ℝ) * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff hconstPos (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have hrpowCombine : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [hrpowCombine]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := hrpowMono
      _ < |((evalBinaryPoly (homogenizeIntPoly d f) x y : ℤ) : ℝ)| := hformLower
      _ ≤ (y : ℝ) ^ d * (d * univariateCoeffL1Norm f * (univariateCoeffL1Norm f + 1) ^ d * |α - x / y|) := hformUpper
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem homogeneousBoundImpliesDyson_holds : HomogeneousBoundImpliesDyson := by
  intro hR d hd β hβ hbetaUpper
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ hbetaUpper
  have hbetaNe : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact dysonApproximationBound_of_homogeneousFormValueBound hd hβ hbetaUpper (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (homogeneousFormValueBound_mono (le_max_left _ _) (le_max_left _ _) hF)

end ArithBounds.WeightedRothBounds
