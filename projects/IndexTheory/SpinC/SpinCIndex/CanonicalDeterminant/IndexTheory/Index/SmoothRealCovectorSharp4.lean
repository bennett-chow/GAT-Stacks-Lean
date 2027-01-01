import IndexTheory.Index.MetricComplexCotangent
import IndexTheory.Index.SpinorWeakLocalization4
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SmoothRealCovectorSharp4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MetricComplexCotangent Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}

/-- The two existing metric dual definitions agree on the original tangent
fiber, by their identical metric-inner characterization. -/
theorem metricCovectorSharp_eq_metricSharp (x : M) (β : TangentSpace I x →L[ℝ] ℝ) :
    metricCovectorSharp g x β = metricSharp g x β.toLinearMap := by
  apply metricFlatLinear_injective g x
  ext X
  exact (metricCovectorSharp_inner g x β X).trans (inner_metricSharp g x β.toLinearMap X).symm

/-- Finite actual orthonormal-frame expansion of the original metric sharp. -/
theorem metricCovectorSharp_eq_sum (x : M) (β : TangentSpace I x →L[ℝ] ℝ)
    (p : MetricTangentCoframe g x) :
    metricCovectorSharp g x β = ∑ j : Fin 4,
      β ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) •
        (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1) := by
  have h := congrArg (p.toContinuousLinearEquiv g).symm
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
      (p.toContinuousLinearEquiv g (metricCovectorSharp g x β)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, metricCovectorSharp_coframe] using h.symm

variable {ι : Type*} (Q : MetricCoframeCover g ι)

/-- Smoothness is derived from the actual original smooth covector and the
supplied moving-frame cover, not assumed as a sharp-regularity premise. -/
theorem contMDiff_metricCovectorSharp (Q : MetricCoframeCover g ι) (β : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiff I I.tangent ∞
      (fun x => (⟨x,metricCovectorSharp g x (β x)⟩ : TangentBundle I M)) := by
  intro x
  let i := Q.indexAt x
  have hx : x ∈ Q.baseSet i := Q.mem_baseSet_at x
  have hn := (Q.isOpen_baseSet i).mem_nhds hx
  have hsum : ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ∑ j : Fin 4,
        β y (((Q.coframe i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) •
          ((Q.coframe i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)⟩ :
        TangentBundle I M)) x := by
    apply ContMDiffAt.sum_section
    intro j _
    have hY := (Q.contMDiffOn_inverse i (EuclideanSpace.single j 1)).contMDiffAt hn
    have hβ := β.contMDiff.contMDiffAt.clm_bundle_apply hY
    rw [contMDiffAt_section] at hβ
    exact hβ.smul_section hY
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    congrArg (TotalSpace.mk y) (metricCovectorSharp_eq_sum y (β y) (Q.coframe i y))

/-- The SAME original metric sharp, now packaged as its genuine smooth tangent section. -/
def sharpSection (β : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _) :=
  ⟨fun x => metricCovectorSharp g x (β x), contMDiff_metricCovectorSharp Q β⟩

theorem sharpSection_apply (β : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    sharpSection Q β x = metricCovectorSharp g x (β x) := rfl

/-- The actual smooth-section map preserves subtraction, without modifying
norms or the original real covector carrier. -/
theorem sharpSection_sub (β γ : SmoothRealOneForm (I := I) (M := M)) :
    sharpSection Q (β - γ) = sharpSection Q β - sharpSection Q γ := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x ((β - γ) x)) X =
    g.inner x (metricCovectorSharp g x (β x) - metricCovectorSharp g x (γ x)) X
  rw [metricCovectorSharp_inner, map_sub, sub_apply,
    metricCovectorSharp_inner, metricCovectorSharp_inner]
  rfl

/-- Actual mvfderiv cutoff differential and pinned DG gradient agree pointwise. -/
theorem metricCovectorSharp_cutoffDifferential_eq_gradFun
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (x : M) :
    metricCovectorSharp g x (cutoffDifferential hχ x) = gradFun g χ x := by
  apply metricFlatLinear_injective g x
  ext X
  change g.inner x (metricCovectorSharp g x (cutoffDifferential hχ x)) X =
    g.inner x (gradFun g χ x) X
  rw [metricCovectorSharp_inner, inner_gradFun]
  exact mvfderiv_real_eq_mfderiv I χ x X

/-- Equality of the actual smooth tangent sections, not merely coordinate values. -/
theorem sharpSection_cutoffDifferential_eq_gradG [I.Boundaryless]
    (χ : C^∞⟮I, M; ℝ⟯) :
    sharpSection Q (cutoffDifferential χ.contMDiff) = gradG g χ := by
  apply ContMDiffSection.ext
  intro x
  exact metricCovectorSharp_cutoffDifferential_eq_gradFun χ.contMDiff x

/-- Positive div-grad sign of the pinned Laplacian, on the original differential. -/
theorem divergence_sharp_cutoffDifferential [I.Boundaryless]
    (χ : C^∞⟮I, M; ℝ⟯) :
    divergenceG g (sharpSection Q (cutoffDifferential χ.contMDiff)) = ΔG g χ := by
  rw [sharpSection_cutoffDifferential_eq_gradG]
  rfl

/-- The concrete correction formula has the sign needed for beta-dchi.
No Poisson solution or selected Coulomb-space identification is asserted. -/
theorem divergence_sharp_sub_cutoffDifferential [I.Boundaryless]
    (β : SmoothRealOneForm (I := I) (M := M)) (χ : C^∞⟮I, M; ℝ⟯) (x : M) :
    divergenceG g (sharpSection Q (β - cutoffDifferential χ.contMDiff)) x =
      divergenceG g (sharpSection Q β) x - ΔG g χ x := by
  have hs : sharpSection Q (β - cutoffDifferential χ.contMDiff) +
      sharpSection Q (cutoffDifferential χ.contMDiff) = sharpSection Q β := by
    rw [sharpSection_sub, sub_add_cancel]
  have hd := divergence_g_add g (sharpSection Q (β - cutoffDifferential χ.contMDiff))
    (sharpSection Q (cutoffDifferential χ.contMDiff)) x
  rw [hs, divergence_sharp_cutoffDifferential] at hd
  exact eq_sub_of_add_eq hd.symm

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual mean-zero source for the future scalar Poisson step, derived from
the existing compact divergence theorem. No Poisson operator is supplied. -/
theorem integral_divergence_sharp_eq_zero [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [CompactSpace M]
    (β : SmoothRealOneForm (I := I) (M := M)) :
    ∫ x, divergenceG g (sharpSection Q β) x ∂riemannianVolumeMeasure I M g = 0 :=
  integral_divergence_eq_zero_of_compact g (sharpSection Q β)
end IndexTheory.Index.SmoothRealCovectorSharp4
