/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedKernelLimit
import RicciFlow.Analysis.Heat.Evolving.PointedKernelMass
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Pseudolocality.Compactness.PointedMassPositivity
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits

/-!
# Positive pointed kernels control the local mass of the same heat evolution

One further subsequence works on every compact set strictly inside backward time.
The positive limit, its unit mass and compact convergence are produced from the
actual kernels and complete geometric limit. Their lower bounds control local
heat mass through the same maps and literal pulled-back Riemannian volumes.
This is an integral estimate; no pointwise Harnack conclusion is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

namespace ClosedPointedFlowLimit

/-- A single further subsequence of the actual kernels has positive lower bounds
on every compact set strictly inside backward time. All density, mass and
convergence hypotheses are produced from the same geometric limit and kernels. -/
theorem exists_pointed_kernel_lower_bounds (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (B : ℝ) (hcap : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ W : Set (ℝ × L.space.M), IsCompact W → W ⊆ Ioo 0 T ×ˢ univ →
        ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, ∀ z ∈ W,
          m ≤ K (L.subseq (φ j)) (X.obj (L.subseq (φ j))).basepoint 0
            (L.maps.map (φ j) z.2) (-z.1) := by
  have hS (i : ℕ) : IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) :=
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  obtain ⟨φ, v, hφ, hv, hv0, _, hcompact, _, heq⟩ :=
    exists_pointed_kernel_smooth_limit L hS (NeZero.pos _) K hK
  have hmass := L.kernel_limit_mass_eq_one hflow K hK hφ hv.continuousOn hcompact
  have hpos := L.positive_density_limit_of_mass_one v hv heq hv0 hmass
    (fun a b ha _ hb => ⟨B, fun t ht x =>
      hcap (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x⟩)
  refine ⟨φ, hφ, fun W hW hsub => ?_⟩
  obtain ⟨m, hm, _, he⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_eventual_positive_lower_bound_of_uniform_limit
      hW (hv.continuousOn.mono hsub) (fun z hz => hpos z.1 (hsub hz).1 z.2)
      (hcompact W hsub hW)
  exact ⟨m, hm, he⟩

omit [NeZero (Module.finrank ℝ E)] [∀ i, PreconnectedSpace (X.obj i).M] in
/-- The exact same-kernel pairing turns a positive density floor into local mass
control. This internal receiver is used below only with the produced floor. -/
private theorem local_heat_mass_le_of_kernel_lower
    (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (k n : ℕ) (hn : L.tail k ≤ n) {Q : Set (L.domain k)} (hQ : IsCompact Q)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x ∈ Q, m ≤ K (L.subseq n) (X.obj (L.subseq n)).basepoint 0
      (L.localMap k n hn x) (-τ))
    {η : ℝ} (hη : η ∈ Ico (-T) 0) (hητ : η ≤ -τ)
    (f : (X.obj (L.subseq n)).M → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x in Q, ENNReal.ofReal
      (kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η f (-τ)
        (L.localMap k n hn x))
      ∂riemannianVolumeMeasure I (L.domain k)
        (localPullMetric (g (L.subseq n) (-τ)) (L.localMap k n hn)
          (L.localDiffeomorph k n hn))) ≤
      (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal
        (kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η f 0
          (X.obj (L.subseq n)).basepoint) := by
  let i := L.subseq n
  let H : (X.obj i).M → ℝ := kernelEvolution (g i) (K i) η f (-τ)
  let w : (X.obj i).M → ℝ := fun y => K i (X.obj i).basepoint 0 y (-τ) * H y
  have hH0 (y : (X.obj i).M) : 0 ≤ H y :=
    RicciFlow.Analysis.Heat.Evolving.Pseudolocality.kernelEvolution_nonneg
      (g i) (hK i) hη.1 hητ (by linarith [hτ.1]) hf0 y
  have hH : Continuous H := ((hK i).solvesContinuousData η hη f hf).continuous.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun y => ⟨⟨hητ, by linarith [hτ.1]⟩, mem_univ y⟩)
  have hw0 (y : (X.obj i).M) : 0 ≤ w y := mul_nonneg
    ((hK i).positive (-τ) 0 (by linarith [hτ.2])
      (by linarith [hτ.1]) le_rfl _ _).le (hH0 y)
  have hwi : Integrable w (riemannianVolumeMeasure I (X.obj i).M (g i (-τ))) :=
    (hK i).integrableEarlier (-τ) 0 (by linarith [hτ.2])
      (by linarith [hτ.1]) le_rfl _ H hH
  have hmass : (∫⁻ y, ENNReal.ofReal (w y)
      ∂riemannianVolumeMeasure I (X.obj i).M (g i (-τ))) =
      ENNReal.ofReal (kernelEvolution (g i) (K i) η f 0 (X.obj i).basepoint) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0)]
    congr 1
    have hh := RicciFlow.Analysis.Heat.Evolving.Pseudolocality.terminalDensity_heat_mass
      (hK i) le_rfl hη (show τ ∈ Ioc 0 (0 - η) from ⟨hτ.1, by linarith⟩)
      hf (X.obj i).basepoint
    simpa only [RicciFlow.Analysis.Heat.Evolving.Pseudolocality.terminalDensity,
      zero_sub, w, H, sliceVolume] using hh
  let μ := riemannianVolumeMeasure I (L.domain k)
    (localPullMetric (g i (-τ)) (L.localMap k n hn) (L.localDiffeomorph k n hn))
  have hmul : ENNReal.ofReal m *
      (∫⁻ x in Q, ENNReal.ofReal (H (L.localMap k n hn x)) ∂μ) ≤
      ENNReal.ofReal (kernelEvolution (g i) (K i) η f 0 (X.obj i).basepoint) := by
    calc
      _ = ∫⁻ x in Q, ENNReal.ofReal m * ENNReal.ofReal (H (L.localMap k n hn x)) ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Q, ENNReal.ofReal (w (L.localMap k n hn x)) ∂μ := by
        apply setLIntegral_mono' hQ.measurableSet
        intro x hx
        dsimp only [w]
        rw [ENNReal.ofReal_mul' (hH0 _)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfloor x hx)) _
      _ ≤ ∫⁻ x, ENNReal.ofReal (w (L.localMap k n hn x)) ∂μ :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ ≤ ∫⁻ y, ENNReal.ofReal (w y)
          ∂riemannianVolumeMeasure I (X.obj i).M (g i (-τ)) :=
        L.local_pullback_mass_le k n hn (-τ) (fun y => ENNReal.ofReal (w y))
      _ = _ := hmass
  have hh := mul_le_mul_right hmul (ENNReal.ofReal m)⁻¹
  rw [ENNReal.inv_mul_cancel_left (ne_of_gt (ENNReal.ofReal_pos.mpr hm))
    ENNReal.ofReal_ne_top] at hh
  exact hh

/-- The same extracted kernels supply both all compact positive floors and local
heat mass bounds through the actual admitted maps. The coefficient and eventual
index precede every nonnegative continuous datum and every allowed cut, including
an equal-time cut. No initial-value bound is required. -/
theorem exists_pointed_kernel_lower_and_local_heat_mass
    (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (B : ℝ) (hcap : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ W : Set (ℝ × L.space.M), IsCompact W → W ⊆ Ioo 0 T ×ˢ univ →
        ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, ∀ z ∈ W,
          m ≤ K (L.subseq (φ j)) (X.obj (L.subseq (φ j))).basepoint 0
            (L.maps.map (φ j) z.2) (-z.1)) ∧
      ∀ (k : ℕ) (Q : Set (L.domain k)), IsCompact Q →
        ∀ (a b : ℝ), 0 < a → a ≤ b → b < T →
          ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, ∃ hj : L.tail k ≤ φ j,
            (∀ τ ∈ Icc a b, ∀ x ∈ Q,
              m ≤ K (L.subseq (φ j)) (X.obj (L.subseq (φ j))).basepoint 0
                (L.localMap k (φ j) hj x) (-τ)) ∧
            ∀ τ ∈ Icc a b, ∀ η ∈ Ico (-T) 0, η ≤ -τ →
              ∀ f : (X.obj (L.subseq (φ j))).M → ℝ, Continuous f →
                (∀ x, 0 ≤ f x) →
                (∫⁻ x in Q, ENNReal.ofReal
                  (kernelEvolution (g (L.subseq (φ j))) (K (L.subseq (φ j))) η f (-τ)
                    (L.localMap k (φ j) hj x))
                  ∂riemannianVolumeMeasure I (L.domain k)
                    (localPullMetric (g (L.subseq (φ j)) (-τ)) (L.localMap k (φ j) hj)
                      (L.localDiffeomorph k (φ j) hj))) ≤
                  (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal
                    (kernelEvolution (g (L.subseq (φ j))) (K (L.subseq (φ j))) η f 0
                      (X.obj (L.subseq (φ j))).basepoint) := by
  obtain ⟨φ, hφ, hfloor⟩ := L.exists_pointed_kernel_lower_bounds hflow K hK B hcap
  refine ⟨φ, hφ, hfloor, ?_⟩
  intro k Q hQ a b ha hab hb
  let W : Set (ℝ × L.space.M) := Icc a b ×ˢ (Subtype.val '' Q)
  have hW : IsCompact W := isCompact_Icc.prod (hQ.image continuous_subtype_val)
  have hsub : W ⊆ Ioo 0 T ×ˢ univ := by
    intro z hz
    exact ⟨⟨ha.trans_le hz.1.1, hz.1.2.trans_lt hb⟩, mem_univ _⟩
  obtain ⟨m, hm, he⟩ := hfloor W hW hsub
  refine ⟨m, hm, ?_⟩
  filter_upwards [he, hφ.tendsto_atTop.eventually (eventually_ge_atTop (L.tail k))]
    with j hj htail
  have hlocal (τ : ℝ) (hτ : τ ∈ Icc a b) (x : L.domain k) (hx : x ∈ Q) :
      m ≤ K (L.subseq (φ j)) (X.obj (L.subseq (φ j))).basepoint 0
        (L.localMap k (φ j) htail x) (-τ) := by
    rw [L.localMap_eq k (φ j) htail]
    exact hj (τ, x) ⟨hτ, mem_image_of_mem _ hx⟩
  refine ⟨htail, hlocal, ?_⟩
  intro τ hτ η hη hητ f hf hf0
  exact L.local_heat_mass_le_of_kernel_lower K hK k (φ j) htail hQ
    ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩ hm (hlocal τ hτ) hη hητ f hf hf0

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
