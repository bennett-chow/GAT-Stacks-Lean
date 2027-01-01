import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.DeRham.SmoothLocalHomology
import IndexTheory.DeRham.TopDegreeDeRhamLocal

/-! # Uniqueness and normalization of smooth fundamental classes

The Kronecker pairing separates smooth singular homology classes. Together with the de Rham
theorem, this shows that integration over closed forms characterizes a homology class uniquely.
Consequently the analytic de Rham fundamental class is independent of the auxiliary metric and
changes sign under orientation reversal. Its identification with an independently constructed
topological fundamental class still requires the local chart integration formula.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Homology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth singular homology classes are determined by their Kronecker pairings with all
cohomology classes. No finite-dimensionality assumption is needed. -/
theorem smoothSingularHomology_ext {k : ℕ} {μ ν : smoothSingularHomology I M k}
    (h : ∀ c : smoothSingularCohomology I M k,
      kroneckerPairing I M k c μ = kroneckerPairing I M k c ν) : μ = ν := by
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro φ
  obtain ⟨c, rfl⟩ := kroneckerPairing_surjective (I := I) (M := M) k φ
  exact h c

end Homology

section DeRham

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- On a compact manifold, periods of closed forms determine a smooth singular homology class. -/
theorem smoothSingularHomology_ext_of_deRham {k : ℕ} {μ ν : smoothSingularHomology I M k}
    (h : ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker,
      kroneckerPairing I M k (deRhamHom k (closedFormToDeRham k η)) μ =
        kroneckerPairing I M k (deRhamHom k (closedFormToDeRham k η)) ν) : μ = ν := by
  apply smoothSingularHomology_ext
  intro c
  obtain ⟨a, rfl⟩ := (deRhamTheorem I k).surjective c
  obtain ⟨η, rfl⟩ := closedFormToDeRham_surjective k a
  exact h η

variable [Nontrivial E] [ConnectedSpace M]

/-- The local characterization of a smooth fundamental class is unique when the chart
integration formula holds at one oriented ball. Top-degree integration is injective by the
connected top-degree de Rham theorem. -/
theorem IsSmoothFundamentalClass.eq_of_chartIntegral {m : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    {μ ν : smoothSingularHomology I M (m + 1)}
    (hμ : IsSmoothFundamentalClass o μ) (hν : IsSmoothFundamentalClass o ν)
    (ψ : OrientedBallParam m o) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / ((m : ℝ) + 1))
    (hchart : ∀ η : DifferentialForm I M (m + 1),
      formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r →
        integralTopForm g o η = integralSimplex η ψ.simplex) : μ = ν := by
  apply smoothSingularHomology_ext_of_deRham
  intro η
  exact (kroneckerPairing_deRhamHom_eq_integralTopForm g o hμ
    (integralDeRham_injective g o) ψ hr0 hr hchart η).trans
    (kroneckerPairing_deRhamHom_eq_integralTopForm g o hν
      (integralDeRham_injective g o) ψ hr0 hr hchart η).symm

end DeRham

section FourManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M}
  {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {μ ν : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4}

/-- The integration property determines the analytic fundamental class uniquely. -/
theorem IsDeRhamFundamentalClass.eq (hμ : IsDeRhamFundamentalClass g o μ)
    (hν : IsDeRhamFundamentalClass g o ν) : μ = ν :=
  smoothSingularHomology_ext_of_deRham fun η => (hμ η).trans (hν η).symm

/-- The analytic fundamental-class property does not depend on the auxiliary metric. -/
theorem isDeRhamFundamentalClass_changeMetric
    (g h : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) :
    IsDeRhamFundamentalClass h o μ ↔ IsDeRhamFundamentalClass g o μ := by
  simp only [IsDeRhamFundamentalClass, integralTopForm_changeMetric g o h]

/-- Reversing orientation changes the sign of a class with the integration property. -/
theorem IsDeRhamFundamentalClass.opposite (hμ : IsDeRhamFundamentalClass g o μ) :
    IsDeRhamFundamentalClass g o.opposite (-μ) := by
  intro η
  rw [map_neg, hμ η, integralTopForm_opposite]

/-- A fundamental class with the integration property is nonzero on a nonempty manifold. -/
theorem IsDeRhamFundamentalClass.ne_zero [Nonempty M]
    (hμ : IsDeRhamFundamentalClass g o μ) : μ ≠ 0 := by
  intro hzero
  have h := hμ ⟨metricVolumeForm g o,
    LinearMap.mem_ker.mpr (exteriorDerivative_eq_zero_of_top o (metricVolumeForm g o))⟩
  rw [hzero, map_zero] at h
  exact (integralTopForm_metricVolumeForm_pos g o).ne' h.symm

variable [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)]

/-- The integration property characterizes the constructed de Rham fundamental class. -/
theorem isDeRhamFundamentalClass_iff_eq :
    IsDeRhamFundamentalClass g o μ ↔ μ = deRhamFundamentalClass' g o := by
  constructor
  · intro hμ
    exact hμ.eq (isDeRhamFundamentalClass_deRhamFundamentalClass' g o)
  · rintro rfl
    exact isDeRhamFundamentalClass_deRhamFundamentalClass' g o

/-- The constructed de Rham fundamental class is independent of the auxiliary metric. -/
theorem deRhamFundamentalClass_changeMetric
    (g h : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    deRhamFundamentalClass' h o = deRhamFundamentalClass' g o :=
  ((isDeRhamFundamentalClass_changeMetric g h o _).mp
    (isDeRhamFundamentalClass_deRhamFundamentalClass' h o)).eq
    (isDeRhamFundamentalClass_deRhamFundamentalClass' g o)

/-- The constructed de Rham fundamental class changes sign under orientation reversal. -/
theorem deRhamFundamentalClass_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    deRhamFundamentalClass' g o.opposite = -deRhamFundamentalClass' g o :=
  (isDeRhamFundamentalClass_deRhamFundamentalClass' g o.opposite).eq
    (isDeRhamFundamentalClass_deRhamFundamentalClass' g o).opposite

end FourManifold

section ConnectedFourManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- On a connected compact oriented four-manifold there is exactly one smooth singular
homology class with the integration property. Finite-dimensionality is derived from the
top-degree de Rham theorem. -/
theorem existsUnique_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    ∃! μ, IsDeRhamFundamentalClass g o μ := by
  let := finiteDimensional_deRhamCohomology_top g o
  refine ⟨deRhamFundamentalClass' g o,
    isDeRhamFundamentalClass_deRhamFundamentalClass' g o, ?_⟩
  intro μ hμ
  exact hμ.eq (isDeRhamFundamentalClass_deRhamFundamentalClass' g o)

end ConnectedFourManifold

end IndexTheory.DeRham
