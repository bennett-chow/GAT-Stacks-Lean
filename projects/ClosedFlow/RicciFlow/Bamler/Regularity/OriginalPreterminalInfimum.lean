/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PreterminalNashInfimum
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling

/-!
# The strict-preterminal original Claim 10.7 on varying source intervals

Original reference zero, terminal time one, the source open terminal ball and
closed strictly-preterminal target windows are literal. Each source retains
its own original interval and full canonical kernel. A common translated
restriction is used only to apply the accepted uniform-convergence consequence;
its actual canonical kernel is identified at every positive target pair.
No terminal-face assertion, revised source contract or full Claim 10.7
completion is claimed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The real infimum in original Claim 10.7 tends to zero on each OPEN
terminal ball and CLOSED window `[θ,b]` with `0 < θ ≤ b < 1`. Original source
domains and manifolds may vary. Every target uses the SAME full original
canonical kernel with original reference zero, including singleton windows. -/
theorem tendsto_sInf_original_nash_on_original_preterminal_cylinder
    (hn : 2 ≤ Module.finrank ℝ E)
    (D : ℕ → RealTimeInterval)
    (F : ∀ j, PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) (D j))
    (hcompact : ∀ j, CompactSpace (F j).M)
    (hconn : ∀ j, ConnectedSpace (F j).M)
    (hinterval : ∀ j, OrdConnected (D j).carrier)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F j).S.base.metric (D j).carrier)
    (hcarrier : ∀ j, Icc (0 : ℝ) 1 ⊆ (D j).carrier) :
    letI : ∀ j, CompactSpace (F j).M := hcompact
    letI : ∀ j, ConnectedSpace (F j).M := hconn
    let g := fun j s => (F j).S.base.metric s
    let K := fun j => intervalHeatKernel (g j) (hinterval j)
      (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) 0 1
      (F j).basepoint) atTop (𝓝 0) →
    ∀ A θ b : ℝ, 0 < A → 0 < θ → θ ≤ b → b < 1 →
      Tendsto (fun j => sInf {z : ℝ | ∃ t ∈ Icc θ b,
        ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
          z = pointedNashEntropy (g j) (K j) 0 t x}) atTop (𝓝 0) := by
  let : ∀ j, CompactSpace (F j).M := hcompact
  let : ∀ j, ConnectedSpace (F j).M := hconn
  dsimp only
  intro hN A θ b hA hθ hθb hb
  let g := fun j s => (F j).S.base.metric s
  let K := fun j => intervalHeatKernel (g j) (hinterval j)
    (hflow j).metric_local_extension
  let J := RealTimeInterval.closed (-1) 0 (by norm_num)
  let X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E) :=
    { obj := fun j => (F j).atTime 1 }
  let S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (F j).M) J :=
    fun j => { base.metric := fun v => g j (1 + v) }
  let : ∀ j, CompactSpace (X.obj j).M := fun j => hcompact j
  let : ∀ j, ConnectedSpace (X.obj j).M := fun j => hconn j
  have hmetric (j : ℕ) : rescaledMetricFamily (g j) 1 zero_lt_one 1 = (S j).base.metric := by
    funext v
    change scaleMetric 1 zero_lt_one (g j (1 + v / 1)) = g j (1 + v)
    rw [div_one]
    exact SmoothRiemannianMetric.ext_inner (fun x w z => by rw [scaleMetric_inner, one_mul])
  have hsub (j : ℕ) : Icc (-1 : ℝ) 0 ⊆ (fun v : ℝ => 1 + v / 1) ⁻¹' (D j).carrier := by
    intro v hv
    apply hcarrier j
    simp only [div_one]
    constructor <;> linarith [hv.1, hv.2]
  have hflowPast (j : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S j).base.metric J.carrier := by
    have hh := (hflow j).parabolic 1 zero_lt_one 1
    change RicciFlow.Geometry.Flow.IsRicciFlowOn
      (rescaledMetricFamily (g j) 1 zero_lt_one 1)
      ((fun v : ℝ => 1 + v / 1) ⁻¹' (D j).carrier) at hh
    rw [hmetric j] at hh
    exact hh.mono (hsub j)
  let Kpast := fun j => intervalHeatKernel (S j).base.metric ordConnected_Icc
    (hflowPast j).metric_local_extension
  have hKpast (j : ℕ) : IsEvolvingHeatKernelOn (S j).base.metric J.carrier (Kpast j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (S j).base.metric ordConnected_Icc
      (hflowPast j).metric_local_extension
  have hKscaled (j : ℕ) : IsEvolvingHeatKernelOn (S j).base.metric J.carrier
      (rescaledKernel (Module.finrank ℝ E) (K j) 1 1) := by
    have hk : IsEvolvingHeatKernelOn (g j) (D j).carrier (K j) :=
      isEvolvingHeatKernelOn_intervalHeatKernel (g j) (hinterval j)
        (hflow j).metric_local_extension
    have hh := hk.parabolic_rescale (hflow j).metric_local_extension 1 zero_lt_one 1
    rw [hmetric j] at hh
    exact hh.mono (hsub j)
  have hpair (j : ℕ) (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) (x y : (F j).M) :
      Kpast j x (v - 1) y (-1) = K j x v y 0 := by
    have hh := (hKscaled j).unique (hKpast j) ordConnected_Icc
      (show (((v - 1), x), ((-1 : ℝ), y)) ∈ kernelDomainOn (F j).M J.carrier from
        ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
          by linarith [hv.1]⟩)
    change Kpast j x (v - 1) y (-1) =
      rescaledKernel (Module.finrank ℝ E) (K j) 1 1 x (v - 1) y (-1) at hh
    have he : 1 + (v - 1) = v := by ring
    simpa only [rescaledKernel, Real.one_rpow, one_mul, div_one, he, add_neg_cancel] using hh
  have hentropy (j : ℕ) (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) (x : (F j).M) :
      pointedNashEntropy (S j).base.metric (Kpast j) (-1) (v - 1) x =
        pointedNashEntropy (g j) (K j) 0 v x := by
    have hvolume : sliceVolume (S j).base.metric (-1) = sliceVolume (g j) 0 := by
      change sliceVolume (fun s => g j (1 + s)) (-1) = sliceVolume (g j) 0
      simp only [sliceVolume, add_neg_cancel]
    have hduration : (v - 1) - (-1) = v - 0 := by ring
    have hintegral :
        (∫ y, Kpast j x (v - 1) y (-1) * Real.log (Kpast j x (v - 1) y (-1))
          ∂sliceVolume (g j) 0) =
        ∫ y, K j x v y 0 * Real.log (K j x v y 0) ∂sliceVolume (g j) 0 := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        congrArg (fun z : ℝ => z * Real.log z) (hpair j v hv x y)
    simp only [pointedNashEntropy, hvolume, hduration, hintegral]
  have hNpast : Tendsto (fun j => pointedNashEntropy (S j).base.metric (Kpast j) (-1) 0
      (F j).basepoint) atTop (𝓝 0) := by
    convert hN using 1
    funext j
    simpa only [sub_self] using hentropy j 1 ⟨zero_lt_one, le_rfl⟩ (F j).basepoint
  have hpast := tendsto_sInf_original_nash_on_preterminal_open_cylinder hn X S
    (fun j => inferInstance) (fun j => inferInstance) ordConnected_Icc
    (by change interior (Icc (-1 : ℝ) 0) ⊆ Ioo (-1) 0; rw [interior_Icc])
    hflowPast (by norm_num : (-1 : ℝ) < 0) (fun _ h => h)
    (fun j => by change g j (1 + 0) = g j 1; rw [add_zero]) hNpast
    A (θ - 1) (b - 1) hA (by linarith) (by linarith) (by linarith)
  change Tendsto (fun j => sInf {z : ℝ | ∃ v ∈ Icc (θ - 1) (b - 1),
    ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
      z = pointedNashEntropy (S j).base.metric (Kpast j) (-1) v x}) atTop (𝓝 0) at hpast
  have hvalues (j : ℕ) :
      {z : ℝ | ∃ v ∈ Icc (θ - 1) (b - 1),
        ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
          z = pointedNashEntropy (S j).base.metric (Kpast j) (-1) v x} =
      {z : ℝ | ∃ t ∈ Icc θ b,
        ∃ x ∈ riemannianBallOf (g j 1) (F j).basepoint A,
          z = pointedNashEntropy (g j) (K j) 0 t x} := by
    ext z
    constructor
    · rintro ⟨v, hv, x, hx, hz⟩
      refine ⟨v + 1, ⟨by linarith [hv.1], by linarith [hv.2]⟩, x, hx, ?_⟩
      have he := hentropy j (v + 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩ x
      rw [add_sub_cancel_right] at he
      exact hz.trans he
    · rintro ⟨t, ht, x, hx, hz⟩
      refine ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, ?_⟩
      exact hz.trans (hentropy j t ⟨hθ.trans_le ht.1, ht.2.trans hb.le⟩ x).symm
  simpa only [hvalues] using hpast

end RicciFlow.Bamler.Regularity
