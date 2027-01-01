import Continuation.SignatureHodgeModeForcing.Forcing
import Continuation.SignatureNativeInteriorH2.Neighborhood

/-! Second-order geometric Sobolev regularity of the actual alternating Hodge modes. -/
noncomputable section
open Bundle MeasureTheory Filter Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis

variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Every fixed smooth ordered probe of an original Hodge mode, including any harmonic
element in its closed domain, has a geometric second-order Sobolev representative. -/
theorem exists_W22_hodgeMode_observation (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ)
    (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range))
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet) (Ω U V : Opens Eucl[ι])
    (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)
    {L : Set Eucl[ι]} (hL : IsCompact L) (hUL : (U : Set Eucl[ι]) ⊆ L) (hLΩ : L ⊆ Ω)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVU : closure (V : Set Eucl[ι]) ⊆ U) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ v := by
  let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
  let f := (rate + 1) • v - tensorL2TwoFormCurvaturePotential g v
  have h : tensorResolventL2 g 0 2 f = v := hodgeMode_eq_tensorResolventL2 g u rate hu
  simpa only [h] using
    exists_W22_rough_resolvent_observation g B f a hK ha Ω U V hΩ hL hUL hLΩ hV hVU

/-- Every point admits a single chart patch on which the true ordered components of all
elements of all Hodge eigenspaces, including the zero eigenspace, have H² representatives. -/
theorem exists_neighborhood_W22_all_hodgeMode_components (g : SmoothRiemannianMetric I M) (a : M) :
    let χ := extChartAt (H := H) (M := M) I a
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    ∃ Ω V : Opens Eucl[ι], χ a ∈ V ∧ V ≤ Ω ∧
      ∃ (K : Set M) (hK : IsCompact K)
        (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
        (hΩ : (Ω : Set Eucl[ι]) ⊆ χ '' K),
        ∀ (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ),
          hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range) →
          ∀ σ : Fin 2 → Fin (Module.finrank ℝ Eucl[ι]),
            ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
              tensorL2ChartComponent g a hK ha Ω hΩ σ
                ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) := by
  obtain ⟨Ω, V, hx, hVΩ, K, hK, ha, hΩ, hreg⟩ := exists_neighborhood_W22_all_rough_components g a
  refine ⟨Ω, V, hx, hVΩ, K, hK, ha, hΩ, fun u rate hu σ => ?_⟩
  let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
  let f := (rate + 1) • v - tensorL2TwoFormCurvaturePotential g v
  have h : tensorResolventL2 g 0 2 f = v := hodgeMode_eq_tensorResolventL2 g u rate hu
  simpa only [h] using hreg 2 σ f

end IndexTheory.Analysis
