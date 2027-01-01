/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactParametrixEntropyLimit
import RicciFlow.Bamler.Entropy.ParametrixEntropyRemainder
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyEnvelope

/-!
# Uniform small-time Nash entropy for one smooth metric family

One fixed compact locally smooth metric family supplies uniform convergence in
both the terminal time and pole, including the terminal slab face. The proof
uses the same actual kernel throughout: the actual finite-parametrix entropy
limit and the actual remainder error are combined using its mass-one entropy
identity. This is not uniformity over a sequence of changing metric families.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry HeatParametrix
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Bamler.Entropy

section NormalizedIdentity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem pointedNash_eq_normalized_integral
    {g : ℝ → SmoothRiemannianMetric I M} {a b T τ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hτ : 0 < τ)
    (ha : a ≤ T - τ) (hb : T ≤ b) (x : M) :
    pointedNashEntropy g K (T - τ) T x =
      (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (∫ y, Real.negMulLog
          (normalizedTerminalDensity (Module.finrank ℝ E) K x T τ y)
          ∂sliceVolume g (T - τ)) - (Module.finrank ℝ E : ℝ) / 2 := by
  have hn := densityNashEntropy_eq_pointedNashEntropy hK ha (by linarith : T - τ < T) hb x
  rw [sub_sub_cancel] at hn
  rw [← hn, densityNashEntropy, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change terminalDensity K x T τ y * terminalPotential (Module.finrank ℝ E) K x T τ y = _
  rw [terminalPotential_eq_neg_log_normalized _ K x T hτ,
    terminalDensity_eq_prefactor_mul_normalized (Module.finrank ℝ E) K x T hτ]
  unfold Real.negMulLog
  ring
end NormalizedIdentity

section InnerProduct
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem uniform_nash_of_actual_atlas
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ : IsOpen J) (hJ₀ : IsOpen J₀)
    (hg₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a b c : ℝ} (hab : a < b) (hac : a < c)
    (habJ : Icc a b ⊆ J) (habJ₀ : Icc a b ⊆ J₀)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) :
    TendstoUniformlyOn (fun τ (p : ℝ × M) => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ univ) := by
  have hp := d.tendstoUniformlyOn_normalized_entropy basis g hJ hJ₀ hg₀ hac habJ habJ₀
    (Module.finrank ℝ E)
  have he := tendstoUniformlyOn_parametrix_entropy_remainder_zero basis g d hab habJ hg hK hac
  rw [Metric.tendstoUniformlyOn_iff] at hp he ⊢
  intro ε hε
  filter_upwards [hp (ε / 2) (half_pos hε), he (ε / 2) (half_pos hε),
    self_mem_nhdsWithin] with τ hpτ heτ hτ p hpt
  have hsource : a ≤ p.1 - τ := by linarith [hpt.1.1, hτ.2]
  have hn := pointedNash_eq_normalized_integral hK hτ.1 hsource hpt.1.2 p.2
  have h1 := hpτ p hpt
  have h2 := heτ p hpt
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [hn]
  let u := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    (∫ y, Real.negMulLog (normalizedTerminalDensity (Module.finrank ℝ E) K p.2 p.1 τ y)
      ∂sliceVolume g (p.1 - τ))
  let v := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    (∫ y, Real.negMulLog (max 0 (normalizedTerminalDensity (Module.finrank ℝ E)
      (atlasParametrix basis g J₀ J d (Module.finrank ℝ E)) p.2 p.1 τ y))
      ∂sliceVolume g (p.1 - τ))
  rw [zero_sub, abs_neg] at h2 ⊢
  rw [abs_sub_comm] at h1
  have h1' : |v - (Module.finrank ℝ E : ℝ) / 2| < ε / 2 := h1
  have h2' : |u - v| < ε / 2 := by
    dsimp only [u, v]
    rw [← mul_sub]
    exact h2
  exact (abs_sub_le u v ((Module.finrank ℝ E : ℝ) / 2)).trans_lt
    (by linarith : |u - v| + |v - (Module.finrank ℝ E : ℝ) / 2| < ε)

private theorem uniform_nash_of_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b c : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a < c) :
    TendstoUniformlyOn (fun τ (p : ℝ × M) => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ univ) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKJ₀ : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hGloc₀ : RicciFlow.Geometry.Metric.Family.LocallySmoothOn G (Ioo (a - ε) (b + ε)) := by
    intro p hp
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hp,
      fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
  have hGloc : MetricFamilyLocallySmoothOn G a b := by
    intro p hp
    have hp' : p ∈ Ioo (a - ε) (b + ε) ×ˢ univ := ⟨hKJ₀ hp.1, mem_univ _⟩
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hp',
      fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
  have hKG : IsEvolvingHeatKernel G a b K := hK.congr_metric (fun t ht => he t ht)
  have h := uniform_nash_of_actual_atlas (stdOrthonormalBasis ℝ E) G d isOpen_Ioo
    isOpen_Ioo hGloc₀ hab hac hKJ hKJ₀ hGloc hKG
  apply h.congr
  filter_upwards [self_mem_nhdsWithin] with τ hτ p hp
  have hs : p.1 - τ ∈ Icc a b := ⟨by linarith [hp.1.1, hτ.2],
    by linarith [hp.1.2, hτ.1]⟩
  simp only [pointedNashEntropy, sliceVolume, he (p.1 - τ) hs]
end InnerProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Uniform small-time Nash entropy for ONE fixed compact locally smooth metric
family, uniformly over all poles and a compact terminal-time interval away from
the initial face. No Ricci-flow equation is assumed. The original actual kernel,
source volume and reference `T-τ` are retained, including terminal times `T=b`.
The modulus may depend on this fixed metric family and its slab. -/
theorem tendstoUniformlyOn_pointedNashEntropy_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b c : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a < c) :
    TendstoUniformlyOn (fun τ (p : ℝ × M) => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ univ) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
  have h := uniform_nash_of_innerProduct hKG hab hG hac
  apply h.congr
  exact Eventually.of_forall (fun _ _ _ => by
    simp only [pointedNashEntropy, ← hdim,
      show ∀ t, sliceVolume G t = sliceVolume g t from
        fun t => sliceVolume_identity_model_pullback Φ.symm (fun _ => rfl) g t])

end RicciFlow.Bamler.Entropy
