/- Reading edition
Defines the proposition that, for a weighted homogeneous integer polynomial G of weighted
degree d, the j-th Witt coefficient of G evaluated at the truncated Witt variables (length n
over the prime field closure) lies in the exact-weight set. That set uses the coordinate
weights w and the bound d * p^(j+1) / p^n, for every j < n.
-/

import P.Roth.E.EffectiveRothParameterReduction

section

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def WittPolynomialCoeffWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) G).coeff j ∈
      exactWeight p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ArithBounds.RothTheorem2
