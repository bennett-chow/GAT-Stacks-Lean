import Continuation.DiracGaussianApproximation.All
import Continuation.DiracGaussianCutoff.CutoffExists

/-! A genuine normal chart family and a constructed smooth cutoff consume the Gaussian limit. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      (∀ x, (x, x) ∈ U) ∧
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      (∀ x : M, riemannianExp I M x '' Metric.ball 0 (8 * ρ) = {y | (x, y) ∈ U}) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧ tsupport η ⊆ U ∧
        (∀ q, η q ∈ Icc 0 1) ∧
        ∀ (g : ℕ → M → ℂ) (N : ℕ),
          (∀ k ∈ Finset.range (N + 1), Continuous (g k)) → ∀ x : M,
          Tendsto (fun t : ℝ => ∫ y,
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) y / (2 * t))) •
                ∑ k ∈ Finset.range (N + 1), t ^ k • (η (x, y) • g k y) ∂s.metricVolume)
            (𝓝[>] 0) (𝓝 (g 0 x)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  have charts := exists_normal_density_phase_charts c
  obtain ⟨ρ, hρ, U, hdiag, hn, hi, _, _, _, hcharts⟩ := charts
  have cutoff := exists_contMDiffMap_one_nhds_tsupport_subset (I.prod I)
    isClosed_diagonal U.isOpen (fun q hq => by
      rcases q with ⟨x, y⟩
      change x = y at hq
      subst y
      exact hdiag x) (n := (⊤ : ℕ∞))
  obtain ⟨η, hηone, hηsupp, hηrange⟩ := cutoff
  refine ⟨ρ, hρ, U, hdiag, hn, hi, η, hηone, hηsupp, hηrange, ?_⟩
  intro g N hg x
  have chart := hcharts x
  obtain ⟨χ, hs, ht, hf, hχ, hχi, _, _, _, _, hpos, hJ, hJ0⟩ := chart
  let f := fun k y => η (x, y) • g k y
  have hηc : Continuous (fun y => η (x, y)) :=
    η.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hfc (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : Continuous (f k) :=
    hηc.smul (hg k hk)
  have hfcompact (k : ℕ) : HasCompactSupport (f k) := (isClosed_tsupport _).isCompact
  have hslice : tsupport (fun y => η (x, y)) ⊆ {y | (x, y) ∈ tsupport η} :=
    closure_minimal (fun y hy => subset_tsupport η hy)
      ((isClosed_tsupport η).preimage (continuous_const.prodMk continuous_id))
  have hfs (k : ℕ) : tsupport (f k) ⊆ {y | (x, y) ∈ χ.target} := by
    intro y hy
    have hηy := hslice (tsupport_smul_subset_left (fun z => η (x, z)) (g k) hy)
    rw [ht]
    exact ⟨hηsupp hηy, c.mem_cover x, mem_univ _⟩
  have himage (y : M) (hy : (x, y) ∈ χ.target) :
      y ∈ riemannianExp I M x '' Metric.ball 0 (8 * ρ) := by
    rw [hi]
    exact (ht ▸ hy).1
  have hlimit := tendsto_integral_normalPhase_polynomial_framed c x x ρ hρ χ
    (c.mem_cover x) hs hf hχ hχi (hn x) himage
    (fun v hv => hpos (x, v) hv) hJ.continuousOn (hJ0 x (c.mem_cover x)) f N hfc
    (fun k _ => hfcompact k) (fun k _ => hfs k)
  have hηx : η (x, x) = 1 :=
    (hηone.filter_mono (nhds_le_nhdsSet (show (x, x) ∈ diagonal M from rfl))).self_of_nhds
  simpa only [f, hηx, one_smul] using hlimit

end Smoothability.SpinSpinCCompatibility
