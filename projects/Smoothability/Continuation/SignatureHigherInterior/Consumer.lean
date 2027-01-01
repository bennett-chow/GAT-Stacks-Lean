import Continuation.SignatureHigherInterior.All

/-! The third-order step for the true local rough equation. -/
noncomputable section
open Bundle MeasureTheory Filter Set TopologicalSpace TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Distributions
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (f : TensorL2 0 k g) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω U V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    (hU : IsCompact (closure (U : Set Eucl[ι]))) (hUΩ : closure (U : Set Eucl[ι]) ⊆ Ω)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVU : closure (V : Set Eucl[ι]) ⊆ U) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    let R := tensorResolventL2 g 0 k f
    (∃ w : Wkp μ U 2 1, Wkp.value 1 w =ᵐ[μ.restrict U] T B f) →
    (∀ Q, ∃ w : Wkp μ U 2 2, Wkp.value 2 w =ᵐ[μ.restrict U] T Q R) →
    ∃ z : Wkp μ V 2 3, Wkp.value 3 z =ᵐ[μ.restrict V] T B R := by
  exact exists_Wkp_rough_resolvent_observation 1 g B f a hK ha Ω U V hΩ hU hUΩ hV hVU
