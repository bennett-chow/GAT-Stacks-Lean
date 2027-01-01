/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowCoordinates
import RicciFlow.Geometry.Manifold.OrderedFlowDifferential
import RicciFlow.Geometry.Manifold.CoframeFamilyUnique

/-! # Local composition of actual global ordered-flow transformations -/

noncomputable section
open Set Filter Metric Manifold DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [Fintype κ]
  (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
  (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
  (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
  (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
  (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
  (hf : ∀ i, ∀ y ∈ (f i).source,
    (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
      (omega y).toContinuousLinearMap)
  (B : E →L[ℝ] E →L[ℝ] E)
  (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
    fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
  (b : Module.Basis κ ℝ E)
  (hcomplete : ∀ i, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
    IsMIntegralCurve γ (fun z => (omega z).symm (b i)))


include hcover htheta hinverse hf hMC

set_option backward.isDefEq.respectTransparency false in
/-- Near zero, the product of two actual global ordered-flow transformations
is another such transformation, with a smooth parameter depending only on
the two time vectors. The equality holds at every initial point on the same
parameter ball. Composition order is explicit: the second time vector acts
first. -/
theorem exists_orderedFlow_local_composition (p₀ : M) :
    ∃ r : ℝ, 0 < r ∧ ∃ m : (κ → ℝ) × (κ → ℝ) → (κ → ℝ),
      ContDiffOn ℝ ∞ m (ball 0 r) ∧ m 0 = 0 ∧
      ∀ q ∈ ball 0 r, ∀ p : M,
        orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
          Finset.univ.toList (m q) p =
        orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
          Finset.univ.toList q.1
          (orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
            Finset.univ.toList q.2 p) := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  let l : List κ := Finset.univ.toList
  let Φ : (κ → ℝ) → M → M := fun t p => orderedFlow V hcomplete l t p
  let C : ((κ → ℝ) × (κ → ℝ)) → M → M := fun q p => Φ q.1 (Φ q.2 p)
  have hV (i : κ) :=
    contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf (b i)
  have hΦ : ContMDiff (𝓘(ℝ, κ → ℝ).prod I) I ∞
      (fun q : (κ → ℝ) × M => Φ q.1 q.2) := contMDiff_orderedFlow_joint V hV hcomplete l
  have hΦzero (p : M) : Φ 0 p = p := orderedFlow_zero V hcomplete l p
  have hΦsnd (p : M) : ContMDiff 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I ∞
      (fun q : (κ → ℝ) × (κ → ℝ) => Φ q.2 p) :=
    hΦ.comp (contDiff_snd.contMDiff.prodMk contMDiff_const)
  have hC (p : M) : ContMDiff 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I ∞
      (fun q => C q p) := hΦ.comp (contDiff_fst.contMDiff.prodMk (hΦsnd p))
  have hCzero (p : M) : C 0 p = p := by
    change Φ 0 (Φ 0 p) = p
    rw [hΦzero, hΦzero]
  have hloc := isLocalDiffeomorphAt_orderedFlow_basis_zero f hcover theta htheta omega
    hinverse hf B hMC b hcomplete p₀
  change IsLocalDiffeomorphAt 𝓘(ℝ, κ → ℝ) I ∞ (fun t => Φ t p₀) 0 at hloc
  have hpoint : C 0 p₀ = Φ 0 p₀ := (hCzero p₀).trans (hΦzero p₀).symm
  have hnear : ∀ᶠ q in 𝓝 (0 : (κ → ℝ) × (κ → ℝ)),
      C q p₀ ∈ hloc.localInverse.source := by
    apply (hC p₀).continuous.continuousAt.preimage_mem_nhds
    exact (congrArg (fun y => hloc.localInverse.source ∈ 𝓝 y) hpoint).mpr
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.mp hnear
  let m : ((κ → ℝ) × (κ → ℝ)) → (κ → ℝ) :=
    fun q => hloc.localInverse (C q p₀)
  have hm : ContDiffOn ℝ ∞ m (ball 0 r) := contMDiffOn_iff_contDiffOn.mp
    (hloc.contMDiffOn_localInverse.comp (hC p₀).contMDiffOn (fun q hq => hrsub hq))
  have hmzero : m 0 = 0 := by
    change hloc.localInverse (C 0 p₀) = 0
    exact (congrArg hloc.localInverse hpoint).trans
      (hloc.localInverse_left_inv hloc.localInverse_mem_target)
  let A : ((κ → ℝ) × (κ → ℝ)) → M → M := fun q p => Φ (m q) p
  have hA (p : M) : ContMDiffOn 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I ∞
      (fun q => A q p) (ball 0 r) :=
    hΦ.comp_contMDiffOn (hm.contMDiffOn.prodMk contMDiffOn_const)
  have hfixed (τ : ((κ → ℝ) × (κ → ℝ)) → κ → ℝ)
      (hτ : ContDiffOn ℝ ∞ τ (ball 0 r)) (p : M)
      (q : (κ → ℝ) × (κ → ℝ)) (hq : q ∈ ball 0 r) (w : (κ → ℝ) × (κ → ℝ)) :
      omega (Φ (τ q) p)
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => Φ (τ y) p) q w) =
      l.foldr (fun i a => (fderiv ℝ (fun y => τ y i) q w) • b i +
        NormedSpace.exp (τ q i • -(B (b i))) a) 0 := by
    have hd := coframe_orderedFlow_comp_mfderiv f hcover theta htheta omega hinverse hf
      B hMC b hcomplete l τ (fun _ => p) isOpen_ball hτ contMDiffOn_const hq w
    simpa only [mfderiv_const, zero_apply, map_zero] using hd
  have hApull (p : M) (q : (κ → ℝ) × (κ → ℝ)) (hq : q ∈ ball 0 r) :
      (omega (A q p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => A y p) q) =
      (omega (A q p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => A y p₀) q) := by
    ext w
    exact (hfixed m hm p q hq w).trans (hfixed m hm p₀ q hq w).symm
  have hCpull (p : M) (q : (κ → ℝ) × (κ → ℝ)) (hq : q ∈ ball 0 r) :
      (omega (C q p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => C y p) q) =
      (omega (C q p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => C y p₀) q) := by
    ext w
    have hp := coframe_orderedFlow_comp_mfderiv f hcover theta htheta omega hinverse hf
      B hMC b hcomplete l Prod.fst (fun y => Φ y.2 p) isOpen_ball
      contDiff_fst.contDiffOn (hΦsnd p).contMDiffOn hq w
    have hp₀ := coframe_orderedFlow_comp_mfderiv f hcover theta htheta omega hinverse hf
      B hMC b hcomplete l Prod.fst (fun y => Φ y.2 p₀) isOpen_ball
      contDiff_fst.contDiffOn (hΦsnd p₀).contMDiffOn hq w
    have hs := (hfixed Prod.snd contDiff_snd.contDiffOn p q hq w).trans
      (hfixed Prod.snd contDiff_snd.contDiffOn p₀ q hq w).symm
    change omega (C q p) (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I
      (fun y => C y p) q w) = omega (C q p₀)
        (mfderiv 𝓘(ℝ, (κ → ℝ) × (κ → ℝ)) I (fun y => C y p₀) q w)
    exact hp.trans ((congrArg (fun z => l.foldr
      (fun i a => (fderiv ℝ (fun y : (κ → ℝ) × (κ → ℝ) => y.1 i) q w) • b i +
        NormedSpace.exp (q.1 i • -(B (b i))) a) z) hs).trans hp₀.symm)
  refine ⟨r, hr, m, hm, hmzero, ?_⟩
  apply eq_of_coframe_pullback_independent_initial f hcover theta htheta
    (fun y => (omega y).toContinuousLinearMap) hinverse hf A C p₀ isOpen_ball
    (convex_ball (0 : (κ → ℝ) × (κ → ℝ)) r).isPreconnected hA
    (fun p => (hC p).contMDiffOn) hApull hCpull
  · intro q hq
    exact hloc.localInverse_right_inv (hrsub hq)
  · exact mem_ball_self hr
  · intro p
    change Φ (m 0) p = C 0 p
    rw [hmzero, hΦzero, hCzero]

end LocalCoframe
