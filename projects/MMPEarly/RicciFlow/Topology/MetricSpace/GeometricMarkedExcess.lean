/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Topology.MetricSpace.MarkedRegularCore
import RicciFlow.Geometry.Metric.MarkedCoreComparison
import RicciFlow.Topology.MetricSpace.MarkedExcess

/-!
# Marked excess from the actual regular-locus geometry

The same measure-produced compact core is pulled back along the regular
embedding for local tensor comparison, then used in the marked-excess theorem.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace Metric.GeometricMarkedExcess
open DifferentialGeometry

/-- The regular-locus embedding ties the measure-produced compact core to the
actual intrinsic tensor comparison; no core-density or core-comparison premise
is supplied. Geometric volume, trace, marking and noncollapse inputs remain. -/
theorem marked_excess_of_regular_geometry :
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H),
  ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
  ∀ (X Y : Type*) (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y),
  @T2Space X tauX → @CompactSpace X tauX → @TopologicalSpace.PseudoMetrizableSpace X tauX →
  @CompactSpace Y tauY → Nonempty Y →
  ∀ (mX : MeasurableSpace X), @BorelSpace X tauX mX →
  ∀ (nu : @Measure X mX), @IsFiniteMeasure X mX nu →
  ∀ (G : Set X), @IsOpen X tauX G → nu Gᶜ = 0 →
  ∀ (i : M → X), @Topology.IsEmbedding M X inferInstance tauX i → range i = G →
  ∀ (b Cv c N Ca : ℝ), 0 < b → 0 < Cv → 0 < c → 0 < N → 0 < Ca →
  ∀ (d : ℝ → MetricSpace X) (mu : ℝ → @Measure X mX)
    (dAmbient D : MetricSpace Y) (pi : @ContinuousMap X Y tauX tauY),
  Function.Surjective pi →
  (∀ t ∈ Ioc 0 b, Metric.OutgoingMarkedLimit.Compatible tauX (d t)) →
  Metric.OutgoingMarkedLimit.Compatible tauY dAmbient →
  Metric.OutgoingMarkedLimit.Compatible tauY D →
  (∀ t ∈ Ioc 0 b, ∀ A : Set X, @MeasurableSet X mX A →
    mu t A ≤ ENNReal.ofReal Cv * nu A) →
  (∀ t ∈ Ioc 0 b, ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c * r ^ N) ≤ mu t {y : X | (d t).dist x y < r}) →
  (∀ t ∈ Ioc 0 b, ∀ x x', dAmbient.dist (pi x) (pi x') ≤ Ca * (d t).dist x x') →
  ∀ (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M),
  (∀ t ∈ Ioc 0 b, ∀ p q : M,
    ENNReal.ofReal ((d t).dist (i p) (i q)) ≤ riemannianEDistOf (g t) p q) →
  (∀ p q : M, ENNReal.ofReal (D.dist (pi (i p)) (pi (i q))) = riemannianEDistOf g0 p q) →
  (∀ L : Set M, IsCompact L → ∀ delta : ℝ, 0 < delta →
    ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ p ∈ L, ∀ v : TangentSpace I p,
      (g t).inner p v v ≤ (1 + delta) ^ 2 * g0.inner p v v) →
  (∀ epsilon delta : ℝ, 0 < epsilon → 0 < delta →
    ∃ K : Set X, K ⊆ G ∧ @IsCompact X tauX K ∧ nu Kᶜ < ENNReal.ofReal delta ∧
      IsCompact (i ⁻¹' K) ∧
      (∀ t ∈ Ioc 0 b, ∀ x : X, ∃ k ∈ K, (d t).dist x k < epsilon) ∧
      (∀ eta : ℝ, 0 < eta → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
        ∀ k ∈ K, ∀ l ∈ K, (d t).dist k l ≤ D.dist (pi k) (pi l) + eta)) ∧
  (let e : ℝ → ℝ := fun t => Metric.MarkedExcess.globalExcess (d t) pi D
   (∀ t ∈ Ioc 0 b, 0 ≤ e t) ∧
   (∀ t ∈ Ioc 0 b, ∀ x x', (d t).dist x x' ≤ D.dist (pi x) (pi x') + e t) ∧
   Tendsto e (𝓝[Ioc 0 b] 0) (𝓝 0) ∧
   (∀ t ∈ Ioc 0 b, ∀ x x', pi x = pi x' → (d t).dist x x' ≤ e t) ∧
   (∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
     ∀ x x', pi x = pi x' → (d t).dist x x' < epsilon) ∧
   (∀ a : ℕ → ℝ, (∀ j, a j ∈ Ioc 0 b) → Tendsto a atTop (𝓝 0) →
     ∃ (n : ℕ → ℕ) (rho : MetricSpace Y),
       StrictMono n ∧ Metric.OutgoingMarkedLimit.Compatible tauY rho ∧
       (∀ y y', dAmbient.dist y y' ≤ Ca * rho.dist y y') ∧
       (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
       Metric.OutgoingMarkedLimit.MarkedConverges atTop (fun j => d (a (n j))) pi rho ∧
       Metric.OutgoingMarkedLimit.Candidate tauY b d pi D rho))
 := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ X Y tauX tauY hT2 hCompactX hPseudo hCompactY hY
    mX hBorel nu hFinite G hG hGnull i hi hrange b Cv c N Ca hb hCv hc hN hCa
    d mu dAmbient D pi hpi hd hAmbient hD hdom hball hlower g0 g hsource htarget htrace
  let : TopologicalSpace X := tauX
  let : TopologicalSpace Y := tauY
  have hcomparison :=
    DifferentialGeometry.Geometry.Metric.MarkedCoreComparison.upper_comparison_of_local_tensor_trace
      E H I M X Y i pi D b hb g0 g d hsource htarget htrace
  have hcores (epsilon delta : ℝ) (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
      ∃ K : Set X, K ⊆ G ∧ IsCompact K ∧ nu Kᶜ < ENNReal.ofReal delta ∧
        IsCompact (i ⁻¹' K) ∧
        (∀ t ∈ Ioc 0 b, ∀ x : X, ∃ k ∈ K, (d t).dist x k < epsilon) ∧
        (∀ eta : ℝ, 0 < eta → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
          ∀ k ∈ K, ∀ l ∈ K, (d t).dist k l ≤ D.dist (pi k) (pi l) + eta) := by
    obtain ⟨K, hKG, hK, hsmall, hdense, _hne⟩ :=
      MarkedRegularCore.exists_compact_regular_core X tauX hT2 hCompactX hPseudo
        mX hBorel nu hFinite G hG hGnull b Cv c N hb hCv hc hN d mu hd hdom hball
        epsilon delta hepsilon hdelta
    have himage : i '' (i ⁻¹' K) = K := by
      apply Subset.antisymm (image_preimage_subset i K)
      intro x hx
      have hxG : x ∈ range i := hrange.symm ▸ hKG hx
      obtain ⟨p, rfl⟩ := hxG
      exact ⟨p, hx, rfl⟩
    have hpre : IsCompact (i ⁻¹' K) := hi.isCompact_iff.mpr (himage.symm ▸ hK)
    refine ⟨K, hKG, hK, hsmall, hpre, hdense, ?_⟩
    intro eta heta
    filter_upwards [hcomparison.2 (i ⁻¹' K) hpre eta heta] with t ht
    intro k hk l hl
    obtain ⟨p, hp, rfl⟩ := (show k ∈ i '' (i ⁻¹' K) from himage.symm ▸ hk)
    obtain ⟨q, hq, rfl⟩ := (show l ∈ i '' (i ⁻¹' K) from himage.symm ▸ hl)
    exact ht p hp q hq
  refine ⟨hcores, ?_⟩
  apply MarkedExcess.globalExcess_tendsto_and_subsequence tauX tauY hCompactX hCompactY hY
    b Ca hb hCa d dAmbient D pi hpi hd hAmbient hD hlower
  intro epsilon hepsilon
  obtain ⟨K, _hKG, hK, _hsmall, _hpre, hdense, hupper⟩ := hcores epsilon 1 hepsilon (by norm_num)
  refine ⟨K, hK, ?_, hupper⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hdense t ht

end Metric.GeometricMarkedExcess
