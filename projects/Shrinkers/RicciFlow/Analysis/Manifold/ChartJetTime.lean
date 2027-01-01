/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import RicciFlow.Analysis.Calculus.TimeSpatialJets
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import DifferentialGeometry.Analysis.Calculus.ContinuousMapDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Time differentiation in the actual finite chart-jet norm

Jointly smooth functions give differentiable curves of actual finite chart
observations. The derivative is the observation of their actual time derivative.
The auxiliary zero extension outside the open time domain has no assertion of
regularity at that domain's boundary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace ChartedSpace
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Observe the actual finite jets at times in the given set; use zero outside
that set solely to obtain a function on the ambient real line. -/
def finiteChartJetObservationOn {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) {J : Set ℝ} (F : ℝ → M → ℝ)
    (hF : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (F t)) (t : ℝ) :
    FiniteChartJetSpace K m := by
  classical
  exact if ht : t ∈ J then finiteChartJetObservation K m (F t) (hF t ht) else 0

/-- At a time in the domain this is precisely the observation of the original
function, with no extension or replacement of its spatial derivatives. -/
theorem finiteChartJetObservationOn_of_mem {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {J : Set ℝ}
    (F : ℝ → M → ℝ) (hF : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (F t))
    {t : ℝ} (ht : t ∈ J) :
    finiteChartJetObservationOn K m F hF t = finiteChartJetObservation K m (F t) (hF t ht) := by
  simp only [finiteChartJetObservationOn, dite_eq_left ht]

/-- A jointly smooth family produces a derivative in the existing finite
product of continuous-map Banach spaces. Its value consists of the actual
spatial jets of the actual scalar time derivative. -/
theorem hasDerivAt_finiteChartJetObservationOn {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {J : Set ℝ} (hJ : IsOpen J)
    (F : ℝ → M → ℝ)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (J ×ˢ univ))
    (hFs : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (F t)) {t : ℝ} (ht : t ∈ J) :
    ∃ hd : ContMDiff I 𝓘(ℝ, ℝ) m (fun y => deriv (fun r => F r y) t),
      HasDerivAt (finiteChartJetObservationOn K m F hFs)
        (finiteChartJetObservation K m (fun y => deriv (fun r => F r y) t) hd) t := by
  let D : ℝ → M → ℝ := fun r y => deriv (fun s => F s y) r
  have hD : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry D) (J ×ˢ univ) := by
    intro p hp
    exact (((hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)).fderiv_fst
      (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))).contMDiffWithinAt
  have hDs (r : ℝ) (hr : r ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) m (D r) := by
    apply contMDiffOn_univ.mp
    exact (hD.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hr, mem_univ _⟩)).of_le (by simp)
  refine ⟨hDs t ht, ?_⟩
  let f := finiteChartJetObservationOn K m F hFs
  let d := finiteChartJetObservationOn K m D hDs
  have hdval : d t = finiteChartJetObservation K m (D t) (hDs t ht) :=
    finiteChartJetObservationOn_of_mem K m D hDs ht
  rw [← hdval]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro q
  let V := (extChartAt I (K i).center).target
  let G : ℝ → E → ℝ := fun r x => F r ((extChartAt I (K i).center).symm x)
  let GD : ℝ → E → ℝ := fun r x => D r ((extChartAt I (K i).center).symm x)
  have hV : IsOpen V := isOpen_extChartAt_target (K i).center
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V) :=
    scalarOnE_contDiffOn_prod (K i).center hF
  have hGD : ContDiffOn ℝ ∞ (Function.uncurry GD) (J ×ˢ V) :=
    scalarOnE_contDiffOn_prod (K i).center hD
  have hj := spatial_iteratedFDeriv_contDiffOn hV hG q.val
  have hjD := spatial_iteratedFDeriv_contDiffOn hV hGD q.val
  have hdc : ContinuousOn (fun p : ℝ × (K i).carrier => d p.1 i q p.2) (J ×ˢ univ) := by
    have hc : ContinuousOn (fun p : ℝ × (K i).carrier =>
        iteratedFDeriv ℝ q.val (GD p.1) p.2.val) (J ×ˢ univ) := hjD.continuousOn.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, (K i).subset_target p.2.property⟩)
    apply hc.congr
    intro p hp
    simp only [d, finiteChartJetObservationOn, dite_eq_left hp.1, finiteChartJetObservation]
    rfl
  apply ContinuousMap.hasDerivAt_of_hasDerivAt_apply
    ((ContinuousMap.continuousOn_of_continuousOn_uncurry (fun r => d r i q) hdc).continuousAt
      (hJ.mem_nhds ht))
  filter_upwards [hJ.mem_nhds ht] with r hr
  intro x
  have hx : x.val ∈ V := (K i).subset_target x.property
  have hjt : DifferentiableAt ℝ (fun s => iteratedFDeriv ℝ q.val (G s) x.val) r :=
    (((hj.contDiffAt ((hJ.prod hV).mem_nhds ⟨hr, hx⟩)).comp r
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
  have hh := hjt.hasDerivAt
  rw [← iteratedFDeriv_deriv_time_comm_on hJ hV hG q.val hr hx] at hh
  have heq : (fun s => f s i q x) =ᶠ[𝓝 r]
      (fun s => iteratedFDeriv ℝ q.val (G s) x.val) := by
    filter_upwards [hJ.mem_nhds hr] with s hs
    simp only [f, finiteChartJetObservationOn, dite_eq_left hs, finiteChartJetObservation]
    rfl
  have hdt : d r i q x = iteratedFDeriv ℝ q.val (fun y => deriv (fun s => G s y) r) x.val := by
    simp only [d, finiteChartJetObservationOn, dite_eq_left hr, finiteChartJetObservation]
    rfl
  rw [hdt]
  exact hh.congr_of_eventuallyEq heq

end ChartedSpace
