/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.VolumeDichotomy.ClosedForwardHeatSubsequence

/-! # Forward local limits in the actual prescribed closed-source embeddings -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- On each relatively compact domain the same assigned embeddings yield a
bounded smooth forward heat limit. Only the actual row heat equation is used. -/
theorem InnerKernelComparison.closedForward_exists_local_limit
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (H : InnerKernelComparison l h G g Φ) (hl : l < h) (hG : IsRicciFlowOn G (Icc l h))
    (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h)) (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ j, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u j)) (Ioo l h ×ˢ univ))
    (huEq : ∀ j, ∀ s ∈ Ioo l h, ∀ y, HasDerivAt (fun t => u j t y)
      (laplacian (LeviCivita (g j s)) (g j s) (u j s) y) s)
    (huRange : ∀ j, ∀ s ∈ Ioo l h, ∀ y, u j s y ∈ Icc 0 1)
    (p : M) (σ : ℕ → ℕ) (hσ : StrictMono σ) (U : Opens M) [Nonempty U]
    (hU : IsCompact (closure (U : Set M))) :
    ∃ (τ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono τ ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo l h ×ˢ (U : Set M)) ∧
      (∀ C, C ⊆ Ioo l h ×ˢ (U : Set M) → IsCompact C →
        TendstoUniformlyOn (fun i z => u (σ (τ i)) z.1 (Φ (σ (τ i)) z.2)) v atTop C) ∧
      (∀ s ∈ Ioo l h, ∀ x : U, HasDerivAt (fun t => v (t,x.val))
        (laplacian (LeviCivita ((G s).restrictOpen U)) ((G s).restrictOpen U)
          (fun y : U => v (s,y.val)) x) s) ∧
      ∀ z ∈ Ioo l h ×ˢ (U : Set M), v z ∈ Icc 0 1 := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  obtain ⟨n₀, hn₀⟩ := H.restrictOpen_tail U hU p σ hσ
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hσ.tendsto_atTop.eventually (H.eventually_isSolutionOn_restrictOpen hl U hU hg))
  let offset := max n₀ n₁
  let j (n : ℕ) := σ (n + offset)
  have hj : StrictMono j := fun _ _ hab => hσ (Nat.add_lt_add_right hab _)
  have hn₀le (n : ℕ) : n₀ ≤ n + offset := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hn₁le (n : ℕ) : n₁ ≤ n + offset := (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hsource (n : ℕ) : (U : Set M) ⊆ (Φ (j n)).source :=
    subset_closure.trans (hn₀ _ (hn₀le n)).2.1
  let m (n : ℕ) (s : ℝ) := (H.extensionMetric (j n) s).restrictOpen U
  let m₀ (s : ℝ) := (G s).restrictOpen U
  let R := H.reference.restrictOpen U
  have hm (n : ℕ) : IsSolutionOn
      ({ base.metric := m n } : SolutionOn (RealTimeInterval.closed l h hl.le)) :=
    hn₁ _ (hn₁le n)
  have hm₀ : IsSolutionOn
      ({ base.metric := m₀ } : SolutionOn (RealTimeInterval.closed l h hl.le)) :=
    isSolutionOn_restrictOpen _ (isSolutionOn_closed_of_isRicciFlowOn hl hG) U
  have hconv (C : Set U) (hC : IsCompact C) (d : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ A : ℕ, ∀ n ≥ A, ∀ s ∈ Icc l h, metricDerivNormSupOn C d (m n s) (m₀ s) R < η :=
    eventually_atTop.1 (H.restrictOpen_jets U j hj C hC d η hη)
  let F (n : ℕ) (x : U) := Φ (j n) x.val
  have hF (n : ℕ) : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F n) :=
    PartialDiffeomorph.isLocalDiffeomorph_restrict_open_of_eqOn (Φ (j n))
      (hsource n) (fun _ _ => rfl)
  have hdiff (n : ℕ) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F n) x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (j n)) x.val v := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Φ (j n) : M → N) ∘ (Subtype.val : U → M)) x v = _
    have hΦ := ((Φ (j n)).contMDiffOn_toFun.contMDiffAt ((Φ (j n)).open_source.mem_nhds
      (hsource n x.2))).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hΦ (hasMFDerivAt_subtype_val U x).mdifferentiableAt
    rw [mfderiv_subtype_val] at hc
    exact congrArg (fun L => L v) hc
  have hmetric (n : ℕ) (s : ℝ) (hs : s ∈ Icc l h) :
      m n s = localPullMetric (g (j n) s) (F n) (hF n) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, hdiff, hdiff]
    exact (hn₀ _ (hn₀le n)).2.2 s hs x v w
  let f (n : ℕ) (z : ℝ × M) := u (j n) z.1 (Φ (j n) z.2)
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      (Ioo l h ×ˢ (U : Set M)) := by
    exact (hu (j n)).comp
      (contMDiffOn_fst.prodMk ((Φ (j n)).contMDiffOn_toFun.comp contMDiffOn_snd
        fun z hz => hsource n hz.2)) (fun z hz => ⟨hz.1,mem_univ _⟩)
  have hPDE (n : ℕ) (s : ℝ) (hs : s ∈ Ioo l h) (x : U) :
      HasDerivAt (fun t => f n (t,x.val))
        (laplacian (LeviCivita (m n s)) (m n s) (fun y : U => f n (s,y.val)) x) s := by
    rw [hmetric n s (Ioo_subset_Icc_self hs)]
    have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u (j n) s) :=
      (hu (j n)).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hs,mem_univ y⟩)
    change HasDerivAt (fun t => u (j n) t (F n x))
      (laplacian (LeviCivita (localPullMetric (g (j n) s) (F n) (hF n)))
        (localPullMetric (g (j n) s) (F n) (hF n)) ((u (j n) s) ∘ F n) x) s
    have hlap := laplacian_localPull (g (j n) s) (F n) (hF n) ⟨u (j n) s,hsmooth⟩ x
    change laplacian (LeviCivita (localPullMetric (g (j n) s) (F n) (hF n)))
      (localPullMetric (g (j n) s) (F n) (hF n)) ((u (j n) s) ∘ F n) x = _ at hlap
    rw [hlap]
    exact huEq (j n) s hs (F n x)
  have hcoef := closedForward_coefficient_time_reversal U
    (parabolicCoefficientConvergence_of_ricci_flow_solutions hl U m m₀ hm hm₀ R hconv)
  obtain ⟨τ,v,hτ,hv,hlim,hvEq,hvRange⟩ := closedForward_exists_smooth_subsequence hl U
    hcoef f hf hPDE (fun n s hs x => huRange (j n) s hs (Φ (j n) x))
  exact ⟨fun n => τ n+offset,v,fun _ _ hab => Nat.add_lt_add_right (hτ hab) _,
    hv,hlim,hvEq,hvRange⟩

end RicciFlow.VolumeDichotomy
