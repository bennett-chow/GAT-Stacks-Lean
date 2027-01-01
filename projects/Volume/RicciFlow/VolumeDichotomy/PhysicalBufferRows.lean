/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalBufferedTests
import RicciFlow.VolumeDichotomy.CenteredOriginalSplitDiagonal

/-! # Buffered comparison data on the same original physical diagonal -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The comparison map in the original physical column after its chart offset. -/
def scalarPhysicalMap (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (q : ℝ) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞ :=
  let d := 2 * scalarSourceDepth n q + 1
  W.scalarComparisonMap d (scalarDiagonalTail W.source n q) (i - (W.tail d).offset)

/-- The scalar-time closed source metric in the original physical column. -/
def scalarPhysicalMetric (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) {q : ℝ} (hq : 0 < q) : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  (scalarDiagonalTail W.source n q).scalarRecanonicalMetric i hq

/-- The scalar-time closed kernel from the actual comparison image of p. -/
def scalarPhysicalMeasure (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (p : M) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (t : ℝ) : Measure N := by
  let : CompactSpace N := ⟨W.source.closed⟩
  exact conjugateKernelMeasure (W.scalarPhysicalMetric n i hq)
    ((scalarDiagonalTail W.source n q).scalarDiagonalKernel i hq hs) h
    (W.scalarPhysicalMap n i q p) t

end CandidateCanonicalLimitWitness

/-- Expanding intervals exhaust the strict past while staying inside each
finite closed row even at the first index. -/
def bufferWindow (h : ℝ) (n : ℕ) : Set ℝ := Icc (-((n : ℝ) + 1)/2) (h-1 / ((n : ℝ) + 2))

theorem bufferWindow_endpoints {h : ℝ} (hh : 0 < h) (n : ℕ) :
    -((n : ℝ) + 1)/2 ≤ h-1 / ((n : ℝ) + 2) ∧ bufferWindow h n ⊆ Ioo (-((n : ℝ) + 1)) h := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hden : 0 < (n : ℝ)+2 := by positivity
  have hlo : 1 / ((n : ℝ) + 2) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  refine ⟨by linarith,fun t ht => ?_⟩
  exact ⟨by linarith [ht.1],by linarith [ht.2,one_div_pos.mpr hden]⟩

theorem eventually_mem_bufferWindow {h t : ℝ} (ht : t < h) :
    ∀ᶠ n in atTop, t ∈ bufferWindow h n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (-2*t) (1/(h-t)))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ)+2 := by positivity
  have hsmall : 1 / ((n : ℝ) + 2) ≤ h-t := by
    apply (div_le_iff₀ hden).mpr
    have hl : 1/(h-t) ≤ (n : ℝ)+2 := by linarith [(le_max_right ..).trans hk.le]
    have := (div_le_iff₀ (sub_pos.mpr ht)).mp hl
    linarith [mul_comm ((n : ℝ) + 2) (h-t)]
  exact ⟨by linarith [(le_max_left ..).trans hk.le],by linarith⟩

namespace CandidateCanonicalLimitWitness

/-- Estimates selected on the same physical row. They retain the mass of
the compact core and the second moment on the larger comparison domain. -/
def retainsScalarBuffer (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (n i : ℕ) (p : M) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2)
    (K U : Set M) : Prop :=
  let Φ := W.scalarPhysicalMap n i q
  closure U ⊆ Φ.source ∧ ∀ t ∈ bufferWindow h n,
    let G := localSignScaledMetric hn q hq t
    let G' := W.scalarPhysicalMetric n i hq t
    let ν := W.scalarPhysicalMeasure n i p hq hs t
    let u := localSignCenteredPotential hn q (f p) t
    (∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y, G.inner y v v ≤
      4 * G'.inner (Φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ y v)) ∧
    MeasurableSet (Φ '' K) ∧ ν.real (Φ '' K)ᶜ < 2*(1 / ((n : ℝ) + 2)) ∧
    IntegrableOn (fun y => (u (Φ.symm y))^2) (Φ '' U) ν ∧
    (∫ y in Φ '' U, (u (Φ.symm y))^2 ∂ν) ≤
      1 + ∫ x in closure U, (u x)^2 ∂transportedPoleMeasure hn μ q h p t

/-- Fixed before diagonal extraction. Distances from the core to the
complement tend to infinity in the time-dependent model metrics. -/
def ModelBufferDomains (hn : normalizedGradientRicciSoliton g f)
    {h : ℝ} (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (p : ℕ → M) (K U : ℕ → Set M) : Prop :=
  ∀ n, IsCompact (K n) ∧ IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ K n ⊆ U n ∧ p n ∈ U n ∧
    ∀ t ∈ bufferWindow h n, ∀ x ∈ K n, ∀ y ∉ U n, ENNReal.ofReal (3*((n : ℝ) + 1)) <
      riemannianEDistOf (localSignScaledMetric hn (q n) (hq n) t) x y

/-- The kernel, metric and moment tests all hold on the same eventual
original columns of every outer row. Additional geometric tests can
therefore be combined with these before extracting the based limit. -/
theorem exists_model_buffer_domains
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hdim : Module.finrank ℝ E = 4)
    {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2)
    (p : ℕ → M) : ∃ K U : ℕ → Set M, ModelBufferDomains hn (h := h) q hq p K U ∧
      ∀ n, ∀ᶠ i in atTop, W.retainsScalarBuffer μ n i (p n) (hq n) (hs n) (K n) (U n) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hbuf (n : ℕ) := exists_canonical_pole_kernel_buffer hn μ hprob hmin (q n) h (hq n)
    ((hs n).trans_lt (half_lt_self (hq n))) (a := -((n : ℝ) + 1)/2) (b := h-1 / ((n : ℝ) + 2))
    (by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]) (p n) ∅ isCompact_empty
    (R := 3*((n : ℝ) + 1)) (by positivity) (ε := 1 / ((n : ℝ) + 2)) (by positivity)
  choose K U hK hU hc hKU _ hp hm hd using hbuf
  refine ⟨K,U,fun n => ⟨hK n,hU n,hc n,hKU n,hp n,hd n⟩,?_⟩
  intro n
  obtain ⟨hab,hwin⟩ := bufferWindow_endpoints hh n
  exact W.scalar_inner_buffered_tests hLu μ hprob hmin hdim n (hq n) (hs n) hh
    (scalarDiagonalTail W.source n (q n)) (p n) hab hwin (hK n) (hc n) (by positivity) (hm n)

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
