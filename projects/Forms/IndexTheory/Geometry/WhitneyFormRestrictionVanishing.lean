import IndexTheory.Geometry.WhitneyFormRestriction
import IndexTheory.Geometry.CollarHalfBoundary

/-! # Smooth four-dimensional forms restricted to compact sets in Whitney coordinates -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BoundedContinuousFunction

namespace IndexTheory.Whitney.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M) (K : Set M) [CompactSpace K]

local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4


/-- Whitney restriction vanishes precisely when all original form components vanish on the
compact domain. No quotient by auxiliary Whitney directions is taken. -/
theorem formRestriction4_eq_zero_iff (Φ : FormsM) :
    W.formRestriction4 K Φ = 0 ↔ TupleVanishesOn Φ K := by
  constructor
  · intro hΦ x hx
    have he := congrArg (fun u : K →ᵇ Whitney.FormFibre4 W.n => u ⟨x,hx⟩) hΦ
    have h0 := congrArg (fun b => W.ρ 0 x (Whitney.FormFibre4.pr₀ b)) he
    have h1 := congrArg (fun b => W.ρ 1 x (Whitney.FormFibre4.pr₁ b)) he
    have h2 := congrArg (fun b => W.ρ 2 x (Whitney.FormFibre4.pr₂ b)) he
    have h3 := congrArg (fun b => W.ρ 3 x (Whitney.FormFibre4.pr₃ b)) he
    have h4 := congrArg (fun b => W.ρ 4 x b.2.2.2.2) he
    change W.ρ 0 x (W.ι 0 x (Φ.1 x)) = W.ρ 0 x 0 at h0
    change W.ρ 1 x (W.ι 1 x (Φ.2.1 x)) = W.ρ 1 x 0 at h1
    change W.ρ 2 x (W.ι 2 x (Φ.2.2.1 x)) = W.ρ 2 x 0 at h2
    change W.ρ 3 x (W.ι 3 x (Φ.2.2.2.1 x)) = W.ρ 3 x 0 at h3
    change W.ρ 4 x (W.ι 4 x (Φ.2.2.2.2 x)) = W.ρ 4 x 0 at h4
    exact ⟨(W.ρ_ι 0 x (Φ.1 x)).symm.trans (h0.trans (map_zero (W.ρ 0 x))),
      (W.ρ_ι 1 x (Φ.2.1 x)).symm.trans (h1.trans (map_zero (W.ρ 1 x))),
      (W.ρ_ι 2 x (Φ.2.2.1 x)).symm.trans (h2.trans (map_zero (W.ρ 2 x))),
      (W.ρ_ι 3 x (Φ.2.2.2.1 x)).symm.trans (h3.trans (map_zero (W.ρ 3 x))),
      (W.ρ_ι 4 x (Φ.2.2.2.2 x)).symm.trans (h4.trans (map_zero (W.ρ 4 x)))⟩
  · intro hΦ
    apply BoundedContinuousFunction.ext
    intro x
    obtain ⟨h0,h1,h2,h3,h4⟩ := hΦ x x.property
    change (W.ι 0 x (Φ.1 x),W.ι 1 x (Φ.2.1 x),W.ι 2 x (Φ.2.2.1 x),
      W.ι 3 x (Φ.2.2.2.1 x),W.ι 4 x (Φ.2.2.2.2 x)) = 0
    have hz (k : ℕ) (a : E [⋀^Fin k]→L[ℝ] ℝ) (ha : a = 0) : W.ι k x a = 0 :=
      (congrArg (fun b : E [⋀^Fin k]→L[ℝ] ℝ => W.ι k x b) ha).trans (map_zero (W.ι k x))
    exact Prod.ext (hz 0 _ h0) (Prod.ext (hz 1 _ h1)
      (Prod.ext (hz 2 _ h2) (Prod.ext (hz 3 _ h3) (hz 4 _ h4))))

end IndexTheory.Whitney.Data
end
