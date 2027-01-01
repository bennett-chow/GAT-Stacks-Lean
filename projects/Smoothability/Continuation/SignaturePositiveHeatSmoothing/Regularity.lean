import Continuation.SignaturePositiveHeatSmoothing.Generator
import Continuation.SignaturePositiveHeatSmoothing.GraphStep
import Continuation.SignatureNativeInteriorH2.Resolvent
import Continuation.SignatureHaarSobolev.Smooth

/-! Smooth scalar observations of positive-time heat on arbitrary native two-form L² data. -/
noncomputable section

open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry TauCeti
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
  (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
  (Ω : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)

private theorem exists_Wkp_heat_observation_add_two (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    ∀ (t : ℝ), 0 < t → ∀ (f : (tensorL2AlternatingProjection g 2).range) (V : Opens Eucl[ι]),
      IsCompact (closure (V : Set Eucl[ι])) → closure (V : Set Eucl[ι]) ⊆ Ω →
      ∀ Q, ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V]
        T Q (twoFormHeatSemigroup g o t f) := by
  let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
  let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  change ∀ (t : ℝ), 0 < t → ∀ (f : (tensorL2AlternatingProjection g 2).range) (V : Opens Eucl[ι]),
    IsCompact (closure (V : Set Eucl[ι])) → closure (V : Set Eucl[ι]) ⊆ Ω →
    ∀ Q, ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V]
      T Q (twoFormHeatSemigroup g o t f)
  induction m with
  | zero =>
    intro t ht f V hV hVΩ B
    let v := twoFormHeatSemigroup g o t f
    let u : (hodgeLaplacianTwoFormL2 g).domain :=
      ⟨v, twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩
    let F := (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v +
      (hodgeLaplacianTwoFormL2 g u : TensorL2 0 2 g)
    have hR : tensorResolventL2 g 0 2 F = (v : TensorL2 0 2 g) :=
      hodgeDomain_eq_tensorResolventL2 g u
    obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
    let U : Opens Eucl[ι] := ⟨U₀, hUo⟩
    obtain ⟨z, hz⟩ := exists_W22_rough_resolvent_observation g B F a hK ha Ω U V hΩ hU
      subset_closure hUΩ hV hVU
    refine ⟨z, ?_⟩
    simpa only [Wkp.value_succ 1, Wkp.value_one, hR] using hz
  | succ m ih =>
    intro t ht f V hV hVΩ B
    let u : (hodgeLaplacianTwoFormL2 g).domain :=
      ⟨twoFormHeatSemigroup g o t f,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩
    obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
    let U : Opens Eucl[ι] := ⟨U₀, hUo⟩
    apply exists_Wkp_hodgeDomain_observation_step g a hK ha Ω hΩ (m + 1) u U V hU hUΩ hV hVU B
    · exact ih t ht f U hU hUΩ
    · let F := -twoFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f
      have hH : hodgeLaplacianTwoFormL2 g u = twoFormHeatSemigroup g o (t / 2) F :=
        hodgeLaplacianTwoFormL2_heatSemigroup_half g o ht f
      obtain ⟨w, hw⟩ := ih (t / 2) (half_pos ht) F U hU hUΩ B
      rw [hH]
      exact ⟨Wkp.lowerOrder (m + 1) w, hw⟩

/-- Each genuine scalar observation of the heat flow at a positive time belongs to every
Sobolev order on the same compactly contained open, for arbitrary alternating L² input. -/
theorem exists_Wkp_twoFormHeatSemigroup_observation (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) (V : Opens Eucl[ι])
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ (twoFormHeatSemigroup g o t f) := by
  have h := fun n => exists_Wkp_heat_observation_add_two g o a hK ha Ω hΩ n t ht f V hV hVΩ B
  rcases m with _ | m
  · obtain ⟨z, hz⟩ := h 0
    exact ⟨Wkp.lowerOrder 0 (Wkp.lowerOrder 1 z), hz⟩
  · rcases m with _ | m
    · obtain ⟨z, hz⟩ := h 0
      exact ⟨Wkp.lowerOrder 1 z, hz⟩
    · exact h m

/-- At positive time the native chart observation has a smooth representative on the requested
open, with a.e. agreement for the original chart basis Haar measure. -/
theorem exists_smooth_twoFormHeatSemigroup_observation (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) (V : Opens Eucl[ι])
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    ∃ s : Eucl[ι] → ℝ, ContDiffOn ℝ ∞ s V ∧
      (tensorL2ChartObservation g B a hK ha Ω hΩ (twoFormHeatSemigroup g o t f) : Eucl[ι] → ℝ)
        =ᵐ[(Module.finBasis ℝ Eucl[ι]).addHaar.restrict V] s :=
  Smoothability.exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
    (exists_Wkp_twoFormHeatSemigroup_observation g o a hK ha Ω hΩ t ht f V hV hVΩ B)

end IndexTheory.Analysis
