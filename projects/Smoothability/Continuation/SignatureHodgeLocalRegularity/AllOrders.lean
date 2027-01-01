import Continuation.SignatureHodgeLocalRegularity.H2
import Continuation.SignatureHodgeLocalRegularity.Probe
import Continuation.SignatureHigherInterior.Resolvent

/-! Interior regularity in every integer Sobolev order for the original Hodge modes. -/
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

private theorem exists_middle_open {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] {V Ω : Opens Y}
    (hV : IsCompact (closure (V : Set Y)))
    (hVΩ : closure (V : Set Y) ⊆ Ω) :
    ∃ U : Opens Y, IsCompact (closure (U : Set Y)) ∧ closure (U : Set Y) ⊆ Ω ∧
      closure (V : Set Y) ⊆ U := by
  obtain ⟨L, hL, hVL, hLΩ⟩ := exists_compact_between hV Ω.isOpen hVΩ
  have hU : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  exact ⟨⟨interior L, isOpen_interior⟩, hL.of_isClosed_subset isClosed_closure hU,
    hU.trans hLΩ, hVL⟩

variable (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain)
  (rate : ℝ)
  (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range))
  (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
  (Ω : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)

include hu

private theorem exists_Wkp_hodgeMode_observation_add_two (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    ∀ (V : Opens Eucl[ι]), IsCompact (closure (V : Set Eucl[ι])) → closure (V : Set Eucl[ι]) ⊆ Ω →
      ∀ Q, ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V] T Q v := by
  let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
  let f := (rate + 1) • v - tensorL2TwoFormCurvaturePotential g v
  let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
  let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  have hR : tensorResolventL2 g 0 2 f = v := hodgeMode_eq_tensorResolventL2 g u rate hu
  change ∀ (V : Opens Eucl[ι]), IsCompact (closure (V : Set Eucl[ι])) →
    closure (V : Set Eucl[ι]) ⊆ Ω → ∀ Q, ∃ z : Wkp μ V 2 (m + 2),
      Wkp.value (m + 2) z =ᵐ[μ.restrict V] T Q v
  induction m with
  | zero =>
    intro V hV hVΩ B
    obtain ⟨U, hU, hUΩ, hVU⟩ := exists_middle_open hV hVΩ
    obtain ⟨z, hz⟩ := exists_W22_hodgeMode_observation g u rate hu B a hK ha Ω U V hΩ
      hU subset_closure hUΩ hV hVU
    refine ⟨z, ?_⟩
    simpa only [Wkp.value_succ 1, Wkp.value_one] using hz
  | succ m ih =>
    intro V hV hVΩ B
    obtain ⟨U, hU, hUΩ, hVU⟩ := exists_middle_open hV hVΩ
    have hSol (Q : Tensor0SField ∞ 2 (I := I) (M := M)) :
        ∃ z : Wkp μ U 2 ((m + 1) + 1), Wkp.value ((m + 1) + 1) z =ᵐ[μ.restrict U]
          T Q (tensorResolventL2 g 0 2 f) := by
      rw [hR]
      exact ih U hU hUΩ Q
    have hInput : ∃ z : Wkp μ U 2 (m + 1), Wkp.value (m + 1) z =ᵐ[μ.restrict U] T B f := by
      let C := (rate + 1) • B - curvaturePotentialTest g B
      have hC : T B f = T C v :=
        tensorL2ChartObservation_smul_sub_curvature g B (rate + 1) a hK ha Ω hΩ
          (u : (tensorL2AlternatingProjection g 2).range)
      obtain ⟨z, hz⟩ := ih U hU hUΩ C
      rw [hC]
      exact ⟨Wkp.lowerOrder (m + 1) z, hz⟩
    obtain ⟨z, hz⟩ := exists_Wkp_rough_resolvent_observation (m + 1) g B f a hK ha Ω U V
      hΩ hU hUΩ hV hVU hInput hSol
    exact ⟨z, hR ▸ hz⟩

/-- All smooth ordered observations of every native Hodge mode have representatives in every
Sobolev order on each compactly contained model open, with the original basis Haar measure. -/
theorem exists_Wkp_hodgeMode_observation
    (V : Opens Eucl[ι]) (hV : IsCompact (closure (V : Set Eucl[ι])))
    (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ v := by
  have h := fun n => exists_Wkp_hodgeMode_observation_add_two g u rate hu a hK ha Ω hΩ n V hV hVΩ B
  rcases m with _ | m
  · obtain ⟨z, hz⟩ := h 0
    exact ⟨Wkp.lowerOrder 0 (Wkp.lowerOrder 1 z), hz⟩
  · rcases m with _ | m
    · obtain ⟨z, hz⟩ := h 0
      exact ⟨Wkp.lowerOrder 1 z, hz⟩
    · exact h m

end IndexTheory.Analysis
