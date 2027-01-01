/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.EmbeddingCompositeMetric
import RicciFlow.VolumeDichotomy.KernelCentralBall
import RicciFlow.VolumeDichotomy.CompactMetricUpper
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness

/-! # Actual central ball mass in all late inner closed approximants -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D M N : Type*} [TopologicalSpace D] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E D] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ D] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space D] [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual inner metric comparisons transfer the common-chart cutoff and
its uniform geometric bounds. No kernel convergence or central barrier
premise is used; the resulting lower mass is in an actual closed source ball. -/
theorem InnerKernelComparison.eventually_central_closedBall_mass
    {l T h : ℝ} (hl : l ≤ 0) (hh : 0 < h) (hhT : h ≤ T)
    (go : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (cmp : InnerKernelComparison l T go g Φ)
    (hg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(go z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc 0 T ×ˢ univ))
    (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f)
    (R : SmoothRiemannianMetric 𝓘(ℝ, E) D) (p : D)
    (χ : SmoothBumpFunction 𝓘(ℝ, E) p) {r ρ C L : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hcompact : IsCompact (riemannianClosedBallOf R p ρ))
    (hsupp : tsupport χ ⊆ riemannianClosedBallOf R p r) (hC : 0 ≤ C) (hL : 0 < L)
    (hLap : ∀ t ∈ Icc 0 T, ∀ y,
      |laplacian (LeviCivita (localPullMetric (go t) f hf)) (localPullMetric (go t) f hf) χ y| ≤ C)
    (hupper : ∀ y ∈ riemannianClosedBallOf R p ρ, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (localPullMetric (go 0) f hf).inner y v v ≤ L * R.inner y v v)
    (K : ℕ → KernelFunction N) (hK : ∀ j, IsEvolvingHeatKernel (g j) 0 h (K j))
    (hsmall : (C+1) * h ≤ 1 / 2) :
    ∀ᶠ j in atTop, 1 / 2 ≤ (timeKernel (sliceVolume (g j)) (K j) 0 h (Φ j (f p))).real
      (riemannianClosedBallOf (g j 0) (Φ j (f p)) (Real.sqrt (2 * L) * r)) := by
  let B := riemannianClosedBallOf R p ρ
  let A := f '' B
  have hA : IsCompact A := hcompact.image hf.contMDiff.continuous
  have hsmallBall : tsupport χ ⊆ B :=
    hsupp.trans (riemannianClosedBallOf_mono R p hrρ.le)
  let u := embeddingCutoff f hf hi p (χ : D → ℝ)
  have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u :=
    embeddingCutoff_contMDiff f hf hi p χ.contMDiff χ.hasCompactSupport
  have hjoint : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry (fun _ : ℝ => u)) (Icc 0 h ×ˢ univ) := (hu.comp contMDiff_snd).contMDiffOn
  have htime : Icc 0 h ⊆ Icc l T := fun t ht => ⟨hl.trans ht.1,ht.2.trans hhT⟩
  have hg' := hg.mono (Set.prod_mono (Icc_subset_Icc le_rfl hhT) Subset.rfl)
  have hconv (Z : Set M) (hZ : IsCompact Z) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc 0 h,
        metricDerivNormSupOn Z m (cmp.extensionMetric j t) (go t) cmp.reference < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (cmp.jets Z hZ m ε hε)
    exact ⟨N,fun j hj t ht => hN j hj t (htime ht)⟩
  have hop := eventually_compact_scalar_operator_error_le cmp.reference cmp.extensionMetric go
    isCompact_Icc (uniqueDiffOn_Icc hh) hconv hg' (fun _ => u) hjoint hA zero_lt_one
  have htwo := eventually_metric_inner_le_two cmp.reference go cmp.extensionMetric hh.le hA hg'
    (fun ε hε => by obtain ⟨N,hN⟩ := hconv A hA 0 ε hε; exact eventually_atTop.mpr ⟨N,hN⟩)
  filter_upwards [cmp.agrees A hA,hop,htwo] with j hj hjo hjtwo
  obtain ⟨U,hU,hAU,hUs,hm⟩ := hj
  let F := embeddingComposite (Φ j) f hf hi p
  let UD : TopologicalSpace.Opens D := ⟨f ⁻¹' U,hU.preimage hf.contMDiff.continuous⟩
  let GD := fun t => localPullMetric (cmp.extensionMetric j t) f hf
  have hUD (y : D) (hy : y ∈ B) : y ∈ UD := hAU ⟨y,hy,rfl⟩
  have hFs (y : D) (hy : y ∈ UD) : y ∈ F.source :=
    (mem_embeddingComposite_source (Φ j) f hf hi p y).mpr (hUs hy)
  have hmetric : ∀ t ∈ Icc 0 h, ∀ y ∈ UD, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      (GD t).inner y v w = (g j t).inner (F y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y w) := by
    intro t ht y hy v w
    exact embeddingComposite_metric_inner (Φ j) f hf hi p y (cmp.extensionMetric j t) (g j t)
      (hUs hy) (hm t (htime ht) (f y) hy) v w
  have hLap' : ∀ t ∈ Ioo 0 h, ∀ y ∈ tsupport χ,
      |laplacian (LeviCivita (GD t)) (GD t) χ y| ≤ C+1 := by
    intro t ht y hy
    have hfy : f y ∈ A := ⟨y,hsmallBall hy,rfl⟩
    have hd := (hjo t ⟨ht.1.le,ht.2.le⟩ (f y) hfy).1
    have hb : |laplacian (LeviCivita (go t)) (go t) u (f y)| ≤ C := by
      rw [embeddingCutoff_laplacian f hf hi p χ.contMDiff (go t) y]
      exact hLap t ⟨ht.1.le,ht.2.le.trans hhT⟩ y
    rw [← embeddingCutoff_laplacian f hf hi p χ.contMDiff (cmp.extensionMetric j t) y]
    have hab := abs_add_le
      (laplacian (LeviCivita (cmp.extensionMetric j t)) (cmp.extensionMetric j t) u (f y) -
        laplacian (LeviCivita (go t)) (go t) u (f y))
      (laplacian (LeviCivita (go t)) (go t) u (f y))
    rw [sub_add_cancel] at hab
    exact hab.trans ((add_le_add hd hb).trans_eq (add_comm 1 C))
  have hroot : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  have hupper' : ∀ y ∈ B, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (g j 0).inner (F y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y v) ≤ (Real.sqrt (2 * L)) ^ 2 * R.inner y v v := by
    intro y hy v
    calc
      _ = (GD 0).inner y v v := (hmetric 0 ⟨le_rfl,hh.le⟩ y (hUD y hy) v v).symm
      _ = (cmp.extensionMetric j 0).inner (f y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v) :=
        localPullMetric_inner _ _ _ _ _ _
      _ ≤ 2 * (go 0).inner (f y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y v) :=
        hjtwo 0 ⟨le_rfl,hh.le⟩ (f y) ⟨y,hy,rfl⟩ _
      _ = 2 * (localPullMetric (go 0) f hf).inner y v v := by rw [localPullMetric_inner]
      _ ≤ 2 * (L * R.inner y v v) := mul_le_mul_of_nonneg_left (hupper y hy v) zero_le_two
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * L)]; ring
  have hmass := transported_bump_central_closedBall_mass F R GD (g j) χ hr hrρ hroot
    (by linarith : 0 ≤ C+1) hsupp (fun y hy => hFs y (hUD y hy)) UD
    (fun y hy => hUD y (hsmallBall hy)) hFs hmetric hLap' hupper' (hK j) hh hsmall
  simpa only [F,embeddingComposite_apply] using hmass

end RicciFlow.VolumeDichotomy
