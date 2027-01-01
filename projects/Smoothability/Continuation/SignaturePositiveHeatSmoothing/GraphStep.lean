import Continuation.SignatureInhomogeneousHodge.Graph
import Continuation.SignatureHigherInterior.Resolvent

/-! A finite-order gain in the original Hodge graph, applied to native heat at positive time. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

variable (g : SmoothRiemannianMetric I M) (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
  (Ω : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)

/-- For a native Hodge graph element, order m of its source and order m+1 of its
solution probes on U give order m+2 of its requested probe on the smaller open V. -/
theorem exists_Wkp_hodgeDomain_observation_step (m : ℕ) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (U V : Opens Eucl[ι]) (hU : IsCompact (closure (U : Set Eucl[ι])))
    (hUΩ : closure (U : Set Eucl[ι]) ⊆ Ω) (hV : IsCompact (closure (V : Set Eucl[ι])))
    (hVU : closure (V : Set Eucl[ι]) ⊆ U) (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    let v : (tensorL2AlternatingProjection g 2).range := u
    (∀ Q, ∃ z : Wkp μ U 2 (m + 1), Wkp.value (m + 1) z =ᵐ[μ.restrict U] T Q v) →
    (∃ z : Wkp μ U 2 m, Wkp.value m z =ᵐ[μ.restrict U] T B (hodgeLaplacianTwoFormL2 g u)) →
    ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V] T B v := by
  let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
  let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  let v : (tensorL2AlternatingProjection g 2).range := u
  let s := hodgeLaplacianTwoFormL2 g u
  let f := (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s
  let C := B - curvaturePotentialTest g B
  have hR : tensorResolventL2 g 0 2 f = (v : TensorL2 0 2 g) :=
    hodgeDomain_eq_tensorResolventL2 g u
  dsimp only
  intro hsol hsource
  obtain ⟨z, hz⟩ := hsol C
  obtain ⟨w, hw⟩ := hsource
  let r := Wkp.lowerOrder m z
  have hr : Wkp.value m r =ᵐ[μ.restrict U] T C v := hz
  let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (ν : Measure Eucl[ι])
      [ν.IsAddHaarMeasure] : Prop :=
    (T B f : Eucl[ι] → ℝ) =ᵐ[ν.restrict U] fun y => T C v y + T B s y
  have hP : P μ := (Smoothability.finBasisHaar_borel_iff @P).mp (by
    let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
    let : BorelSpace Eucl[ι] := ⟨rfl⟩
    change (T B f : Eucl[ι] → ℝ) =ᵐ[_] _
    rw [show T B f = T C v + T B s from hodgeDomain_roughForcing_observation g u B a hK ha Ω hΩ]
    exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUΩ)
      (Lp.coeFn_add (T C v) (T B s)))
  have hin : Wkp.value m (r + w) =ᵐ[μ.restrict U] T B f := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value m r) (Wkp.value m w), hr, hw, hP]
      with y hy hyr hyw hyp
    exact (hy.trans (congrArg₂ (· + ·) hyr hyw)).trans hyp.symm
  have hs (Q) : ∃ z : Wkp μ U 2 (m + 1),
      Wkp.value (m + 1) z =ᵐ[μ.restrict U] T Q (tensorResolventL2 g 0 2 f) := by
    rw [hR]
    exact hsol Q
  obtain ⟨z, hz⟩ := exists_Wkp_rough_resolvent_observation m g B f a hK ha Ω U V
    hΩ hU hUΩ hV hVU ⟨r + w, hin⟩ hs
  exact ⟨z, hR ▸ hz⟩

end IndexTheory.Analysis
