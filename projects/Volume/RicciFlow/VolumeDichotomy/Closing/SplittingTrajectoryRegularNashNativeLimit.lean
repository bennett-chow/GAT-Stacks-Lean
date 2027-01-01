/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalBound
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCoefficientData
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCylinderEquation
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeEllipticity
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashMixedJets
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits

/-! # One smooth limit of the true native kernel blowups on all positive ages -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The retained pole, scale sequence and inverse physical Gram matrix stay
fixed. Probability and a Gaussian identification are conclusions to be
proved from the actual concentration estimate, not fields assumed here. -/
structure RegularNativeKernelBlowupLimit (φ : F.RegularChart) (p : φ.Carrier)
    (t : φ.times) (r : ℕ → ℝ≥0) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  kernelLimit : ℝ → φ.Coord → ℝ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry kernelLimit)
    ((Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord))
  converges : MapCInfConvergenceOnCompacts ((Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord))
    (fun n q => regularNativeKernelBlowup φ p t (r (subsequence n)) q.1 q.2)
    (Function.uncurry kernelLimit)
  nonnegative : ∀ σ : ℝ, 0 < σ → ∀ x : φ.Coord, 0 ≤ kernelLimit σ x
  equation : ∀ σ : ℝ, 0 < σ → ∀ x : φ.Coord,
    parabolicNondivergenceOperator
      (fun i j _ => (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹ i j)
      (fun _ _ => 0) (fun _ => 0) kernelLimit (parabolicPoint σ x) = 0
  slab_bound : ∀ {a b : ℝ}, 0 < a → a < b → ∃ M : ℝ≥0,
    ∀ σ ∈ Icc a b, ∀ x : φ.Coord, |kernelLimit σ x| ≤ M

private theorem positive_age_cylinder_cover
    {E : Type*} [NormedAddCommGroup E] (q : ℝ × E) (hq : 0 < q.1) :
    ∃ i : ℕ, q.1 ∈ Ioo (2 / ((i : ℝ) + 3)) ((i : ℝ) + 3) ∧
      q.2 ∈ Metric.ball (0 : E) ((i : ℝ) + 2) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (max (2 / q.1) (max q.1 ‖q.2‖))
  have hdiv : 2 / q.1 < (i : ℝ) := (le_max_left _ _).trans_lt hi
  have ht : q.1 < (i : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hi
  have hx : ‖q.2‖ < (i : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hden : 0 < (i : ℝ) + 3 := by positivity
  have hlo : 2 / ((i : ℝ) + 3) < q.1 := by
    apply (div_lt_iff₀ hden).mpr
    have hh := (div_lt_iff₀ hq).mp hdiv
    nlinarith
  refine ⟨i,⟨hlo,by linarith⟩,?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith


private theorem mixed_jets_on_compact_cylinder
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → ℝ × V → W} {g : ℝ × V → W}
    (hconv : MapCInfConvergenceOnCompacts univ f g)
    (hsmooth : ∀ K : Set (ℝ × V), IsCompact K →
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) K)
    (hg : ContDiff ℝ ∞ g) {a b R : ℝ} (hab : a < b) (k m : ℕ) :
    TendstoUniformlyOn
      (fun n q => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun t => f n (t,y)) (Icc a b) q.1) q.2)
      (fun q => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun t => g (t,y)) (Icc a b) q.1) q.2)
      atTop (Icc a b ×ˢ Metric.closedBall (0 : V) R) := by
  let U : Set (ℝ × V) := Ioo (a - 1) (b + 1) ×ˢ Metric.ball (0 : V) (R + 1)
  let K : Set (ℝ × V) := Icc (a - 1) (b + 1) ×ˢ Metric.closedBall (0 : V) (R + 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hUK : U ⊆ K := by
    intro q hq
    exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,Metric.ball_subset_closedBall hq.2⟩
  have hlocal : MapCInfConvergenceOnCompacts U f g :=
    fun J hJ _ q => hconv J hJ (subset_univ _) q
  apply eventually_smooth_mixed_within_jets_of_mapCInf isOpen_Ioo Metric.isOpen_ball
    (uniqueDiffOn_Icc hab) isCompact_Icc ?_ (isCompact_closedBall _ _) ?_ hlocal
    ((hsmooth K hK).mono (fun n hn => hn.mono hUK)) hg.contDiffOn k m
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · exact Metric.closedBall_subset_ball (by linarith)


private theorem native_blowups_eventually_nonnegative
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (ht : φ.times ∈ 𝓝 (t : ℝ))
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ σ ∈ Icc a b, ∀ x : φ.Coord,
      0 ≤ regularNativeKernelBlowup φ p t (r n) σ x := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ht
  have hsmall : ∀ᶠ n in atTop, (r n : ℝ) ^ 2 * b < ε := by
    have hh : Tendsto (fun n => (r n : ℝ) ^ 2 * b) atTop (𝓝 0) := by
      simpa using (hlim.pow 2).mul_const b
    exact hh.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  intro σ hσ x
  have hrn : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hσpos : 0 < σ := ha.trans_le hσ.1
  have hage : 0 < (r n : ℝ) ^ 2 * σ := by positivity
  have hageSmall : (r n : ℝ) ^ 2 * σ < ε :=
    (mul_le_mul_of_nonneg_left hσ.2 (sq_nonneg _)).trans_lt hn
  let v : ℝ := (t : ℝ) - (r n : ℝ) ^ 2 * σ
  have hbefore : v < (t : ℝ) := by dsimp only [v]; linarith
  have hvball : v ∈ Metric.ball (t : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,
      show v - (t : ℝ) = -((r n : ℝ) ^ 2 * σ) by dsimp only [v]; ring,
      abs_neg,abs_of_pos hage]
    exact hageSmall
  have hv : v ∈ φ.openTimes := ⟨hball hvball,
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (Metric.isOpen_ball.mem_nhds hvball) hball)⟩
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hv.2
    (φ.times_subset hv.1) (φ.times_subset t.2) hbefore
  rw [regularNativeKernelBlowup_eq_actual_density hI hIl φ p t (r n) σ x hv hbefore]
  exact mul_nonneg (pow_nonneg (r n).coe_nonneg _)
    (φ.kernelDensity_nonneg (φ.toSpaceTime (p,t)) hkt _)


/-- Actual scalar bounds are the only analytic estimate supplied to this
construction. All coefficient, ellipticity, smoothness, positivity and PDE
inputs are derived from the same native regular kernel. -/
theorem exists_regularNativeKernelBlowup_limit_of_scalar_bounds
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (hbound : ∀ a b : ℝ, 0 < a → a < b → ∃ M : ℝ≥0,
      ∀ᶠ n in atTop, ∀ σ ∈ Icc a b, ∀ x : φ.Coord,
        |regularNativeKernelBlowup φ p t (r n) σ x| ≤ M) :
    Nonempty (RegularNativeKernelBlowupLimit φ p t r) := by
  classical
  let S : Set (ℝ × φ.Coord) := Ioi 0 ×ˢ univ
  let f : ℕ → (ℝ × φ.Coord) → ℝ :=
    fun n q => regularNativeKernelBlowup φ p t (r n) q.1 q.2
  let chart : ℕ → OpenPartialHomeomorph (ℝ × φ.Coord) (ℝ × φ.Coord) :=
    fun _ => OpenPartialHomeomorph.refl _
  let lower : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 3)
  let innerLower : ℕ → ℝ := fun i => 2 / ((i : ℝ) + 3)
  let upper : ℕ → ℝ := fun i => (i : ℝ) + 3
  let outerRadius : ℕ → ℝ := fun i => (i : ℝ) + 3
  let innerRadius : ℕ → ℝ := fun i => (i : ℝ) + 2
  let U : ℕ → Set φ.Coord := fun i => Metric.ball 0 ((i : ℝ) + 4)
  let K : ℕ → Set (ℝ × φ.Coord) :=
    fun i => Icc (lower i) (upper i) ×ˢ Metric.closedBall 0 (outerRadius i)
  let e := EuclideanSpace.basisFun
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ
  let Ginv := (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
  let A := fun (_ : ℕ) n σ (x : φ.Coord) => Matrix.of (fun i j =>
    regularNativeRescaledPrincipal φ p t (r n) i j (parabolicPoint σ x))
  let B := fun (_ : ℕ) n σ (x : φ.Coord) =>
    regularNativeRescaledDriftVector φ p t (r n) (parabolicPoint σ x)
  let C := fun (_ : ℕ) n σ (x : φ.Coord) =>
    regularNativeRescaledPotential φ p t (r n) c d (parabolicPoint σ x)
  have hlower (i : ℕ) : 0 < lower i := by dsimp only [lower]; positivity
  have hinner (i : ℕ) : 0 < innerLower i := by dsimp only [innerLower]; positivity
  have haa (i : ℕ) : lower i < innerLower i := by
    dsimp only [lower,innerLower]
    apply div_lt_div_of_pos_right (by norm_num)
    positivity
  have hab (i : ℕ) : innerLower i < upper i := by
    dsimp only [innerLower,upper]
    apply (div_lt_iff₀ (by positivity : 0 < (i : ℝ) + 3)).mpr
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [sq_nonneg (i : ℝ)]
  have hab' (i : ℕ) : lower i < upper i := (haa i).trans (hab i)
  have hK (i : ℕ) : IsCompact (K i) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhds hct htd)
    intro s hs
    exact φ.ordConnected_times.out hc hd ⟨hs.1.le,hs.2.le⟩
  have ht : (t : ℝ) ∈ φ.openTimes := ⟨t.2,mem_nhdsWithin_of_mem_nhds htimes⟩
  have htI : I ∈ 𝓝 (t : ℝ) := mem_of_superset htimes φ.times_subset
  have hco := regularNativeRescaledCoefficients_converge φ p t hc hd hct htd r hlim
  have hsm (J : Set (ℝ × φ.Coord)) (hJ : IsCompact J) :=
    eventually_regularNativeRescaledCoefficients_smooth_on_compact φ p t hc hd hct htd r hlim J hJ
  have hchart (i : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × φ.Coord) 𝓘(ℝ, ℝ × φ.Coord) ∞
      (chart i) (chart i).source := by
    change ContMDiffOn 𝓘(ℝ, ℝ × φ.Coord) 𝓘(ℝ, ℝ × φ.Coord) ∞ id univ
    exact contMDiffOn_id
  have hcover : ∀ q ∈ S, ∃ i, q ∈ (chart i).source ∧
      chart i q ∈ Icc (innerLower i) (upper i) ×ˢ Metric.ball 0 (innerRadius i) ∧
      (chart i).source ∩ chart i ⁻¹'
        (Icc (innerLower i) (upper i) ×ˢ Metric.ball 0 (innerRadius i)) ∈
        𝓝[S] q := by
    intro q hq
    obtain ⟨i,hti,hxi⟩ := positive_age_cylinder_cover q hq.1
    refine ⟨i,mem_univ _,⟨⟨hti.1.le,hti.2.le⟩,hxi⟩,?_⟩
    change (univ ∩ id ⁻¹' (Icc (innerLower i) (upper i) ×ˢ
      Metric.ball 0 (innerRadius i))) ∈ 𝓝[S] q
    rw [preimage_id,univ_inter]
    apply mem_nhdsWithin_of_mem_nhds
    apply mem_of_superset ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hti,hxi⟩)
    intro z hz
    exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2⟩
  have hsub (i : ℕ) : Icc (lower i) (upper i) ×ˢ Metric.ball 0 (outerRadius i) ⊆ K i :=
    fun _ hq => ⟨hq.1,Metric.ball_subset_closedBall hq.2⟩
  have hAu (i j l) : MapCInfConvergenceOnCompacts univ
      (fun n (q : ℝ × φ.Coord) => A i n q.1 q.2 j l) (fun _ => Ginv j l) := by
    simpa only [A,Matrix.of_apply,Ginv] using hco.1 j l
  have hBu (i) : MapCInfConvergenceOnCompacts univ
      (fun n (q : ℝ × φ.Coord) => B i n q.1 q.2) (fun _ => 0) := hco.2.1
  have hCu (i) : MapCInfConvergenceOnCompacts univ
      (fun n (q : ℝ × φ.Coord) => C i n q.1 q.2) (fun _ => 0) := hco.2.2
  obtain ⟨θ,g,hθ,hgSmooth,hlocal,huniform,hpatch,hfull,hpositive⟩ :=
    exists_smooth_chart_parabolic_limit (I := 𝓘(ℝ, ℝ × φ.Coord))
      f S chart hchart lower innerLower upper outerRadius innerRadius (fun _ => 0)
      haa hab (fun i => by dsimp [innerRadius]; positivity)
      (fun i => by dsimp [innerRadius,outerRadius]; linarith) U
      (fun _ => Metric.isOpen_ball)
      (fun i => Metric.closedBall_subset_ball (by dsimp [outerRadius,U]; linarith)) hcover
      e A (fun _ _ _ => Ginv) B (fun _ _ _ => 0) C (fun _ _ _ => 0)
      (fun i => by
        simpa only [f,chart,U,OpenPartialHomeomorph.refl_symm,
          OpenPartialHomeomorph.refl_apply,id_eq] using
          eventually_regularNativeKernelBlowup_smooth_on_cylinder hI hIl φ p t ht htI r hr hlim
            (a := lower i) (b := upper i) (R := (i : ℝ) + 4) (hlower i) (hab' i))
      (fun i => by
        filter_upwards [hsm (K i) (hK i)] with n hn
        intro j l
        simpa only [A,Matrix.of_apply] using (hn.1 j l).mono (hsub i))
      (fun i => (hsm (K i) (hK i)).mono (fun n hn => hn.2.1.mono (hsub i)))
      (fun i => (hsm (K i) (hK i)).mono (fun n hn => hn.2.2.mono (hsub i)))
      (fun i => Eventually.of_forall (fun n σ hσ x hx =>
        regularNativeRescaledPrincipal_isHermitian φ p t (r n) (parabolicPoint σ x)))
      (fun i => by
        obtain ⟨ell,hell,hevent⟩ := regularNative_scaled_principal_eventually_uniformly_elliptic
          φ p t hc hd hct htd (fun n => (r n : ℝ)) hlim (K i) (hK i)
        refine ⟨ell,hell,hevent.mono ?_⟩
        intro n hn σ hσ x hx z
        have h := hn (σ,x) ⟨hσ,Metric.ball_subset_closedBall hx⟩ z
        simpa only [A,Matrix.of_apply,regularNativeRescaledPrincipal,
          parabolicMatrixCoefficientRescale,
          parabolicDilationAt,parabolicTranslation,parabolicDilation,parabolicPoint_time,
          parabolicPoint_space] using h)
      (fun i => by
        obtain ⟨M,hM⟩ := hbound (lower i) (upper i) (hlower i) (hab' i)
        exact ⟨M,hM.mono (fun n hn σ hσ x _ => hn σ hσ x)⟩)
      (fun i => by
        simpa only [A,B,C,f,chart,e,regularNativeRescaledDriftVector,
          OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,id_eq] using
          eventually_regularNativeKernelBlowup_cylinder_equation hI hIl φ p t ht htI hct htd
            r hr hlim (a := lower i) (b := upper i) (R := outerRadius i) (hlower i) (hab' i))
      (fun _ _ _ => contDiffOn_const)
      (fun i j l k m => mixed_jets_on_compact_cylinder (hAu i j l)
        (fun J hJ => (hsm J hJ).mono (fun n hn => hn.1 j l)) contDiff_const (hab' i) k m)
      (fun _ => contDiffOn_const)
      (fun i k m => mixed_jets_on_compact_cylinder (hBu i)
        (fun J hJ => (hsm J hJ).mono (fun n hn => hn.2.1)) contDiff_const (hab' i) k m)
      (fun _ => contDiffOn_const)
      (fun i k m => mixed_jets_on_compact_cylinder (hCu i)
        (fun J hJ => (hsm J hJ).mono (fun n hn => hn.2.2)) contDiff_const (hab' i) k m)
  refine ⟨{
    subsequence := θ
    strictMono := hθ
    kernelLimit := fun σ x => g (σ,x)
    smooth := hgSmooth.contDiffOn
    converges := ?_
    nonnegative := ?_
    equation := ?_
    slab_bound := ?_ }⟩
  · have hId := hfull (OpenPartialHomeomorph.refl (ℝ × φ.Coord)) (by
      change ContMDiffOn 𝓘(ℝ, ℝ × φ.Coord) 𝓘(ℝ, ℝ × φ.Coord) ∞ id univ
      exact contMDiffOn_id)
    have hS : IsOpen S := isOpen_Ioi.prod isOpen_univ
    have hId' : MapCInfConvergenceOnCompacts S (fun n => f (θ n)) g := by
      simpa [S,hS.interior_eq] using hId
    have huncurry : Function.uncurry (fun σ x => g (σ,x)) = g := by
      funext q
      rcases q with ⟨σ,x⟩
      rfl
    change MapCInfConvergenceOnCompacts S (fun n => f (θ n))
      (Function.uncurry (fun σ x => g (σ,x)))
    rw [huncurry]
    exact hId'
  · have hpos : ∀ i, ∀ᶠ n in atTop,
        ∀ q ∈ Icc (innerLower i) (upper i) ×ˢ Metric.ball 0 (innerRadius i),
          0 ≤ f n ((chart i).symm q) := by
      intro i
      filter_upwards [native_blowups_eventually_nonnegative hI hIl φ p t htimes r hr hlim
        (a := innerLower i) (b := upper i) (hinner i)] with n hn
      intro q hq
      exact hn q.1 hq.1 q.2
    intro σ hσ x
    exact hpositive hpos (σ,x) ⟨hσ,mem_univ _⟩
  · intro σ hσ x
    obtain ⟨i,hti,hxi⟩ := positive_age_cylinder_cover (σ,x) hσ
    have heq := (hpatch i).2.2.2.2 σ ⟨hti.1.le,hti.2.le⟩ x hxi
    have hbri := cylinderOperator_eq_time_sub_euclidean_terms (innerLower i) (upper i)
      (fun _ _ => Ginv) (fun _ _ _ => (0 : ℝ)) (fun s y => g (s,y)) (parabolicPoint σ x)
    simp only [parabolicPoint_time,parabolicPoint_space,parabolicDriftTerm,zero_smul,
      Finset.sum_const_zero,sub_zero] at hbri
    simp only [zero_mul,e,chart,OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply,id_eq] at heq
    rw [hbri,derivWithin_of_mem_nhds (Icc_mem_nhds hti.1 hti.2)] at heq
    simpa only [Ginv,parabolicNondivergenceOperator,parabolicVariableMatrixOperator,
      parabolicLowerOrderTerm,parabolicPotentialTerm,parabolicDriftTerm,parabolicTimeDerivative,
      deriv,parabolicPoint_time,parabolicPoint_space,Pi.sub_apply,Pi.add_apply,
      zero_smul,Finset.sum_const_zero,zero_mul,add_zero,sub_zero] using heq
  · intro a b ha hab
    obtain ⟨M,hM⟩ := hbound a b ha hab
    refine ⟨M,?_⟩
    intro σ hσ x
    have hq : (σ,x) ∈ S := ⟨ha.trans_le hσ.1,mem_univ _⟩
    have hpt := (huniform {(σ,x)} (by simpa only [singleton_subset_iff] using hq)
      isCompact_singleton).tendsto_at
        (show (σ,x) ∈ ({(σ,x)} : Set (ℝ × φ.Coord)) from mem_singleton _)
    have hev : ∀ᶠ n in atTop, |f (θ n) (σ,x)| ≤ M :=
      (hθ.tendsto_atTop.eventually hM).mono (fun n hn => hn σ hσ x)
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hpt) hev


section Original
universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- The original closed presentation supplies all scalar estimates in the
native smooth blowup construction. No supplied regularity, kernel cap,
PDE, covariance, derivative bound, or compactness premise remains. -/
theorem original_exists_regularNativeKernelBlowup_limit
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier)
    (t : φ.times) (ht : (t : ℝ) ∈ φ.openTimes)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    Nonempty (RegularNativeKernelBlowupLimit φ p t r) := by
  have hbefore : (t : ℝ) < h := (congrArg (fun A : Set ℝ => (t : ℝ) ∈ A)
    (P.originalOpenPairs_times full none)).mp (φ.times_subset t.2)
  have htI : (P.originalOpenPairs none).times ∈ 𝓝 (t : ℝ) :=
    (congrArg (fun A : Set ℝ => A ∈ 𝓝 (t : ℝ))
      (P.originalOpenPairs_times full none)).mpr (Iio_mem_nhds hbefore)
  have hφ : φ.times ∈ 𝓝 (t : ℝ) := by
    have hh' := ht.2
    rwa [nhdsWithin_eq_nhds.mpr htI] at hh'
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hφ
  let c : ℝ := (t : ℝ) - ε / 2
  let d : ℝ := (t : ℝ) + ε / 2
  have hc : c ∈ φ.times := hball (by
    rw [Metric.mem_ball,Real.dist_eq,
      show c - (t : ℝ) = -(ε / 2) by dsimp only [c]; ring,
      abs_neg,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hd : d ∈ φ.times := hball (by
    rw [Metric.mem_ball,Real.dist_eq,
      show d - (t : ℝ) = ε / 2 by dsimp only [d]; ring,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hct : c < (t : ℝ) := by dsimp only [c]; linarith
  have htd : (t : ℝ) < d := by dsimp only [d]; linarith
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ s ∈ (P.originalOpenPairs none).times,
      ∃ v ∈ (P.originalOpenPairs none).times, v < s := by
    intro s hs
    have hs' : s < h := (congrArg (fun A : Set ℝ => s ∈ A)
      (P.originalOpenPairs_times full none)).mp hs
    refine ⟨s - 1, ?_, by linarith⟩
    apply (congrArg (fun A : Set ℝ => s - 1 ∈ A)
      (P.originalOpenPairs_times full none)).mpr
    change s - 1 < h
    linarith
  apply exists_regularNativeKernelBlowup_limit_of_scalar_bounds hI hIl φ p t hc hd hct htd r hr hlim
  intro a b ha _
  obtain ⟨M,hM,hbound⟩ := original_native_rescaled_kernel_eventually_bounded P hdim full hpole hH
    h17 hthree φ p t ht r (NNReal.tendsto_coe.mp hlim) hr (a := a) (b := b) ha
  exact ⟨⟨M,hM.le⟩,hbound⟩
end Original

end RicciFlow.VolumeDichotomy.Closing
