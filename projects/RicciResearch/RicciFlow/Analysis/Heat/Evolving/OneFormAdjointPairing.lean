/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormIntegratedEnergy
import RicciFlow.Geometry.Flow.RicciFlow.OneFormPairingEvolution
import RicciFlow.Geometry.Metric.CovariantFamilyPairing
import RicciFlow.Geometry.Operator.CovariantLaplacianGreen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner

/-! The genuine backward adjoint equation for one-form Hodge heat under
Ricci flow, and conservation of its evolving geometric L² pairing.
This module identifies the adjoint equation; it does not construct its solutions. -/

noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The backward adjoint of Hodge heat for the changing covector metric
and Riemannian volume: beta' = -roughLap beta - Ric# beta + R beta.
Joint regularity is required through the endpoints; the PDE is interior. -/
structure IsOneFormAdjointHeatSolution (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ)
    (beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
    (fun p : ℝ × M => (⟨p.2, beta p.1 p.2⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
      (fun x => Tensor0SSpace 1 I x))) (Icc s t ×ˢ univ)
  equation : ∀ r ∈ Ioo s t, ∀ (x : M) (v : TangentSpace I x),
    HasDerivAt (fun a => beta a x (fun _ : Fin 1 => v))
      ((-roughLap0SField (g r) (beta r) x -
        covariantEndomorphismAction0S (beta r x) (ricciSharp (g r) x) +
        metricScalarAt (g r) x • beta r x) (fun _ : Fin 1 => v)) r

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (Icc s t ×ˢ univ))
  {alpha beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
  (ha : IsOneFormHeatSolution g s t alpha)
  (hb : IsOneFormAdjointHeatSolution g s t beta)

include hg ha hb

/-- The geometric pairing of the forward and backward solutions is
continuous through both endpoints of the closed time interval. -/
theorem continuousOn_integral_oneForm_adjoint_pairing :
    ContinuousOn (fun r => ∫ x, inner0S (g r) x 1 (alpha r x) (beta r x)
      ∂riemannianVolumeMeasure I M (g r)) (Icc s t) := by
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun x i j => (chartGramMatrix_joint_contMDiffOn g (Icc s t) hg x i j).continuousOn)
    (fun r x => inner0S (g r) x 1 (alpha r x) (beta r x))
    (inner_covariant_family_contMDiffOn g (fun r x => alpha r x)
      (fun r x => beta r x) hg ha.smooth hb.smooth).continuousOn isCompact_univ
  intro r _ x hx
  exact False.elim (hx (mem_univ x))

/-- The actual evolving geometric pairing has zero derivative in the
open interval. The scalar term in the adjoint cancels volume variation. -/
theorem hasDerivAt_integral_oneForm_adjoint_pairing {r : ℝ} (hr : r ∈ Ioo s t)
    (hflow : ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun a => (g a).inner x v w) (-2 * ricciTensor (g r) x v w) r) :
    HasDerivAt (fun a => ∫ x, inner0S (g a) x 1 (alpha a x) (beta a x)
      ∂riemannianVolumeMeasure I M (g a)) 0 r := by
  let μ := riemannianVolumeMeasure I M (g r)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  let F := fun a x => inner0S (g a) x 1 (alpha a x) (beta a x)
  have hF := inner_covariant_family_contMDiffOn g (fun a x => alpha a x)
    (fun a x => beta a x) hg ha.smooth hb.smooth
  have hraw := first_var_joint (f := F) isOpen_Ioo hr
    (fun x i j => (chartGramMatrix_joint_contMDiffOn g (Icc s t) hg x i j).mono
      (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩))
    (hF.mono (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩))
  have hA : Integrable
      (fun x => inner0S (g r) x 1 (roughLap0SField (g r) (alpha r) x) (beta r x)) μ :=
    Continuous.integrable_of_hasCompactSupport
      (inner0S_contMDiff (g r) (roughLap0SField (g r) (alpha r)) (beta r)).continuous
      (HasCompactSupport.of_compactSpace _)
  have hB : Integrable
      (fun x => inner0S (g r) x 1 (alpha r x) (roughLap0SField (g r) (beta r) x)) μ :=
    Continuous.integrable_of_hasCompactSupport
      (inner0S_contMDiff (g r) (alpha r) (roughLap0SField (g r) (beta r))).continuous
      (HasCompactSupport.of_compactSpace _)
  apply hraw.congr_deriv
  change (∫ x, deriv (fun a => F a x) r +
    (1 / 2) * traceTimeDerivMetric I g r x * F r x ∂μ) = 0
  calc
    _ = ∫ x, inner0S (g r) x 1 (roughLap0SField (g r) (alpha r) x) (beta r x) -
        inner0S (g r) x 1 (alpha r x) (roughLap0SField (g r) (beta r) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [(oneForm_heat_adjoint_pairing_time_derivative g alpha beta (hflow x)
        (ha.equation r hr x) (hb.equation r hr x)).deriv,
        traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hflow x]
      dsimp only [F]
      ring
    _ = 0 := by
      rw [integral_sub hA hB, integral_inner_roughLap_eq, sub_self]

/-- Forward Hodge heat and its true backward adjoint preserve their
geometric L² pairing at every time, including both endpoints. -/
theorem integral_oneForm_adjoint_pairing_eq
    (hflow : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun a => (g a).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    {r : ℝ} (hr : r ∈ Icc s t) :
    (∫ x, inner0S (g r) x 1 (alpha r x) (beta r x)
      ∂riemannianVolumeMeasure I M (g r)) =
      ∫ x, inner0S (g s) x 1 (alpha s x) (beta s x)
        ∂riemannianVolumeMeasure I M (g s) := by
  let F := fun a => ∫ x, inner0S (g a) x 1 (alpha a x) (beta a x)
    ∂riemannianVolumeMeasure I M (g a)
  have hc : ContinuousOn F (Icc s t) := continuousOn_integral_oneForm_adjoint_pairing hg ha hb
  have hd (a : ℝ) (ha' : a ∈ Ioo s t) : HasDerivAt F 0 a :=
    hasDerivAt_integral_oneForm_adjoint_pairing hg ha hb ha' (hflow a ha')
  have hm : MonotoneOn F (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t) hc
    · rw [interior_Icc]
      exact fun a ha' => (hd a ha').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha'
      rw [(hd a ha').deriv]
  have hn : AntitoneOn F (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hc
    · rw [interior_Icc]
      exact fun a ha' => (hd a ha').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha'
      rw [(hd a ha').deriv]
  exact le_antisymm (hn ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1)
    (hm ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1)

end RicciFlow.Analysis.Heat.Evolving
