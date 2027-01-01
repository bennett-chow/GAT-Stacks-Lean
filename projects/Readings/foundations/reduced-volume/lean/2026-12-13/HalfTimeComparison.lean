/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialReducedLength
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeSetLower

/-!
# Two parts of a comparison path to the initial slice

Perelman, *The entropy formula for the Ricci flow and its geometric applications*, §7.3.
We use the pinned library's reduced length, minimizing rays, geometric gluing theorem
and reduced volume. Both the scalar and velocity terms are evaluated in the actual
flow metric. Our uniform constants depend on the initial diameter and the scalar
bound through the fixed joining time. A curvature bound on the individual closed
slab justifies the path theory and need not be uniform in the observation time.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.ReducedVolume

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

private local instance : NeZero (Module.finrank ℝ E₃) := ⟨by simp⟩

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace E₃ M]
  [IsManifold I₃ ∞ M] [T2Space M] [T2Space (TangentBundle I₃ M)]
  [CompactSpace M] {J : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On a complete initial metric, write a minimizing geodesic on [0,1] with
constant speed equal to the distance between its endpoints. -/
private theorem initial_geodesic (g : SmoothRiemannianMetric I₃ M) (q y : M)
    (hfinite : riemannianEDistOf (I := I₃) g q y ≠ ⊤) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ ∧ γ 0 = q ∧ γ 1 = y ∧
      ∀ s, g.inner (γ s) (lVelocity (I := I₃) γ s) (lVelocity (I := I₃) γ s) =
        (riemannianEDistOf (I := I₃) g q y).toReal ^ 2 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₃ M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₃ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E₃ (fun x : M ↦ TangentSpace I₃ x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₃ M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I₃ M).toPseudoEMetricSpace
  let : @CompleteSpace M (PseudoEMetricSpace.toUniformSpace (α := M)) := inferInstance
  have hn : IsMetricNorm (I := I₃) (M := M) g :=
    fun x v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I₃) g x v
  have hdist := riemannianEDistOf_eq_riemannianEDist (I := I₃) g hn
  rw [hdist] at hfinite ⊢
  obtain ⟨v, hv, hnorm⟩ := minExp_of_ne_top (I := I₃) g hn q y hfinite
  refine ⟨intrinsicGeodesic (I := I₃) g hn q v, contMDiffOn_univ.mp
    (intrinsicGeodesic_contMDiffOn (I := I₃) g hn q v), intrinsicGeodesic_zero _ _ _ _, hv, ?_⟩
  intro s
  exact (intrinsicGeodesic_speedSq_eq (I := I₃) g hn q v s).trans
    (by rw [← hnorm, Real.sq_sqrt (gInner_self_nonneg (I := I₃) g q v)])

omit [IsManifold I₃ ∞ M] [T2Space M] [T2Space (TangentBundle I₃ M)] [CompactSpace M] in
/-- Velocity in the square-root clock is the ordinary velocity times the derivative
of the clock change. This statement uses the tangent-space identifications. -/
private theorem velocity_reparametrize (γ : ℝ → M) (f : ℝ → ℝ) (s c : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ γ (f s)) (hf : HasDerivAt f c s) :
    lVelocity (I := I₃) (γ ∘ f) s = c • lVelocity (I := I₃) γ (f s) := by
  let A : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f s) :=
    modelLinearMapToTangent (x := s) (y := f s) (A := c • ContinuousLinearMap.id ℝ ℝ)
  have hclock : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s A := by
    apply HasFDerivAt.hasMFDerivAt_model
    convert hf.hasFDerivAt using 1
    ext
    simp [mul_comm]
  have hmodel := congrArg tangentLinearMapToModel (hγ.hasMFDerivAt.comp s hclock).mfderiv
  rw [tangentLinearMapToModel_comp,
    show tangentLinearMapToModel A = c • ContinuousLinearMap.id ℝ ℝ from
      tangentLinearMapToModel_modelLinearMapToTangent] at hmodel
  have heval := congrArg (fun L : ℝ →L[ℝ] E₃ ↦ L 1) hmodel
  apply (tangentSpaceModelContinuousLinearEquiv (I := I₃) (γ (f s))).injective
  simpa only [lVelocity, tangentLinearMapToModel_apply,
    tangentSpaceModelContinuousLinearEquiv_apply, tangentSpaceModelContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Function.comp_apply, smul_apply,
    id_eq, map_smul] using heval

/-- The ordinary geodesic is run at constant speed in backward time σ.
In the library clock u = √σ its speed acquires the factor 2u. -/
private theorem initial_arc (g : SmoothRiemannianMetric I₃ M) (q y : M)
    {a b δ D : ℝ} (hδ : 0 < δ) (hδeq : b ^ 2 - a ^ 2 = δ)
    (hdist : riemannianEDistOf (I := I₃) g q y ≤ ENNReal.ofReal D) (hD : 0 ≤ D) :
    ∃ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I₃ 1 β ∧ β a = q ∧ β b = y ∧
      ∀ s, 0 ≤ s → g.inner (β s) (lVelocity (I := I₃) β s) (lVelocity (I := I₃) β s)
        ≤ (2 * s * D / δ) ^ 2 := by
  have hfin : riemannianEDistOf (I := I₃) g q y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  obtain ⟨γ, hγ, hq, hy, hspeed⟩ := initial_geodesic g q y hfin
  let f : ℝ → ℝ := fun s ↦ (s ^ 2 - a ^ 2) / δ
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  refine ⟨γ ∘ f, hγ.comp hf.contMDiff, ?_, ?_, ?_⟩
  · simpa [f] using hq
  · simpa [f, hδeq, hδ.ne'] using hy
  intro s hs
  have hder : HasDerivAt f (2 * s / δ) s := by
    convert (((hasDerivAt_pow 2 s).sub_const (a ^ 2)).div_const δ) using 1
    simp
  change g.inner (γ (f s)) (lVelocity (I := I₃) (γ ∘ f) s) (lVelocity (I := I₃) (γ ∘ f) s) ≤ _
  rw [velocity_reparametrize γ f s _ (hγ.mdifferentiableAt (by simp)) hder,
    gInner_smul_self, hspeed]
  have hd := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq (ENNReal.toReal_ofReal hD)
  calc
    (2 * s / δ) ^ 2 * (riemannianEDistOf (I := I₃) g q y).toReal ^ 2 ≤ (2 * s / δ) ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg hD).mpr hd) (sq_nonneg _)
    _ = _ := by ring

/-- The second part of the comparison path. Here δ is its duration in backward
time, so δ = b² − a² in the regularized clock. The speed bound in the initially
chosen metric is transported by the Ricci flow equation before integrating. -/
private theorem final_leg_action_le
    (S : SolutionOn (I := I₃) (M := M) J) (hS : IsSolutionOn S)
    {t δ a b K D : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ^ 2 = t) (hδeq : b ^ 2 - a ^ 2 = δ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hslab : Icc 0 δ ⊆ J.carrier) (hreg : Ioo 0 δ ⊆ J.regular)
    (hRic : ∀ s ∈ Ioo 0 δ, ∀ x : M, ∀ v : TangentSpace I₃ x,
      0 ≤ S.ricciAt s x (vec2 v v))
    (hR : ∀ s ∈ Icc 0 δ, ∀ x : M, S.scalar s x ≤ K)
    (q y : M) (hdist : riemannianEDistOf (I := I₃) (S.base.metric 0) q y ≤ ENNReal.ofReal D) :
    ∃ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I₃ 1 β ∧ β a = q ∧ β b = y ∧
      lRegularizedAction S t β a b ≤ b * δ * (K + (D / δ) ^ 2) := by
  obtain ⟨β, hβ, hq, hy, hspeed⟩ := initial_arc (S.base.metric 0) q y hδ hδeq hdist hD
  refine ⟨β, hβ, hq, hy, ?_⟩
  have hclock (s : ℝ) (hs : s ∈ Icc a b) : t - s ^ 2 ∈ Icc 0 δ := by
    have hlow := (sq_le_sq₀ ha (ha.trans hs.1)).mpr hs.1
    have hupp := (sq_le_sq₀ (ha.trans hs.1) (ha.trans hab.le)).mpr hs.2
    constructor <;> linarith
  have hL := lRegLag_integrable_on_carrier S hS.smoothMetric ⟨hS.scalarCont⟩ t a b β hβ
    (fun s hs ↦ hslab (hclock s (by simpa only [uIcc_of_le hab.le] using hs)))
  let C := K + (D / δ) ^ 2
  have hC : 0 ≤ C := add_nonneg hK (sq_nonneg _)
  have hlinear : IntervalIntegrable (fun s : ℝ ↦ 2 * s * (b * C)) volume a b :=
    ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) :
      lRegularizedLagrangian S t β s ≤ 2 * s * (b * C) := by
    have hs0 := ha.trans hs.1
    have ht := hclock s hs
    have hanti := CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior
      S hS hslab hreg hRic (β s) (lVelocity (I := I₃) β s)
    have hm := hanti (show 0 ∈ Icc (0 : ℝ) δ from ⟨le_rfl, hδ.le⟩) ht ht.1
    have hkin := hm.trans (hspeed s hs0)
    have hcurv := mul_le_mul_of_nonneg_left (hR _ ht (β s)) (show 0 ≤ 2 * s ^ 2 by positivity)
    calc
      lRegularizedLagrangian S t β s ≤ (1/2 : ℝ) * (2 * s * D / δ) ^ 2 + 2 * s ^ 2 * K :=
        add_le_add (mul_le_mul_of_nonneg_left hkin (by norm_num)) hcurv
      _ = 2 * s * (s * C) := by dsimp [C]; ring
      _ ≤ 2 * s * (b * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 hC) (by positivity)
  have hbound := intervalIntegral.integral_mono_on hab.le hL hlinear hpoint
  calc
    lRegularizedAction S t β a b ≤ ∫ u in a..b, 2 * u * (b * C) := hbound
    _ = b * δ * C := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
      rw [← hδeq]
      ring

variable [ConnectedSpace M]

/-- At any observation after the midpoint, every initial point obeys the same
reduced-distance estimate. The starting mark is arbitrary. -/
theorem initial_reduced_distance_le
    (S : SolutionOn (I := I₃) (M := M) J) (hS : IsSolutionOn S)
    {T t K D : ℝ} (hT : 0 < T) (ht : T / 2 < t) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hcarrier : Icc 0 t ⊆ J.carrier) (hregular : Ioc 0 t ⊆ J.regular)
    (hbounded : ∃ B : ℝ, ∀ s ∈ Icc 0 t, ∀ x : M,
      normSq0S (I := I₃) (S.base.metric s) x 4 (S.base.rm04 s x) ≤ B)
    (hRic : ∀ s ∈ Ioo 0 (T / 2), ∀ x : M, ∀ v : TangentSpace I₃ x,
      0 ≤ S.ricciAt s x (vec2 v v))
    (hR : ∀ s ∈ Icc 0 (T / 2), ∀ x : M, S.scalar s x ≤ K)
    (hdiam : ∀ q y : M, riemannianEDistOf (I := I₃) (S.base.metric 0) q y ≤ ENNReal.ofReal D)
    (p y : M) :
    redLength S t p y t ≤ 3/2 + T * K / 4 + D ^ 2 / T := by
  let δ := T / 2
  let σ := t - δ
  let a := Real.sqrt σ
  let b := Real.sqrt t
  have hδ : 0 < δ := half_pos hT
  have hσ : 0 < σ := sub_pos.mpr ht
  have ht0 : 0 < t := hδ.trans ht
  have ha : 0 < a := Real.sqrt_pos.mpr hσ
  have hb : 0 < b := Real.sqrt_pos.mpr ht0
  have ha2 : a ^ 2 = σ := Real.sq_sqrt hσ.le
  have hb2 : b ^ 2 = t := Real.sq_sqrt ht0.le
  have hab : a < b := Real.sqrt_lt_sqrt hσ.le (sub_lt_self _ hδ)
  have hδeq : b ^ 2 - a ^ 2 = δ := by rw [hb2, ha2]; dsimp [σ]; ring
  have hcarrierδ : Icc (0 : ℝ) δ ⊆ J.carrier := fun _ h ↦ hcarrier ⟨h.1, h.2.trans ht.le⟩
  have hregularδ : Ioo (0 : ℝ) δ ⊆ J.regular := fun _ h ↦ hregular ⟨h.1, h.2.le.trans ht.le⟩
  let σ' := t - δ / 2
  have hσσ' : σ < σ' := by dsimp [σ, σ']; linarith
  have hmidslab : Icc (t - σ') t ⊆ Ioc 0 t := by
    intro s hs; exact ⟨by dsimp [σ'] at hs; linarith [hs.1], hs.2⟩
  obtain ⟨B, hB⟩ := hbounded
  have hbounded' := fun s (hs : s ∈ Icc (t - σ') t) ↦ hB s ⟨(hmidslab hs).1.le, hs.2⟩
  have hc : RiemannianMetricComplete (I := I₃) (S.base.metric t) := by
    exact DifferentialGeometry.RiemannianMetricComplete.of_compact (I := I₃) _
  obtain ⟨q', hq'⟩ := exists_redLen_le S hS B t σ' σ hc hσ hσσ'
    (hmidslab.trans hregular) hbounded' p
  have hsub := Icc_subset_Icc_left (b := t) (sub_le_sub_left hσσ'.le t)
  obtain ⟨q, Z, hmin, hend, _, hleast⟩ := exists_redMin_vec S hS B t hc σ hσ
    ((hsub.trans hmidslab).trans hregular) (fun s hs ↦ hbounded' s (hsub hs)) p
  let α := lRegularizedCurve S t p Z
  have hspec := (mem_lMinDomain S t p Z σ).mp hmin
  obtain ⟨_, _, hdom⟩ := (mem_lExpPosDom S t p Z σ).mp hspec.1
  have hα := lRegularizedCurve_c1On S hS t p Z hdom
  have hαq : α a = q := hend
  have hminaction : lRegularizedAction S t α 0 a = lCost S t p q σ := by
    rw [← lLength_squareRootReparametrization_eq_lRegularizedAction S t α σ hσ.le]
    exact hspec.2.trans (by rw [hend])
  have hlow : redLength S t p q σ ≤ 3/2 := by
    simpa using (hleast q').trans hq'
  have hfirst : lRegularizedAction S t α 0 a ≤ 3 * a := by
    rw [hminaction]
    have hbnd := (div_le_iff₀ (show 0 < 2 * a by positivity)).mp hlow
    linarith only [hbnd]
  obtain ⟨β, hβ, hq, hy, hsecond⟩ := final_leg_action_le S hS hδ ha.le hab hb2 hδeq
    hK hD hcarrierδ hregularδ hRic hR q y (hdiam q y)
  have hback (s : ℝ) (hs : s ∈ Icc 0 b) : t - s ^ 2 ∈ J.carrier := by
    apply hcarrier
    have hss := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
    exact ⟨by linarith only [hss, hb2], sub_le_self _ (sq_nonneg _)⟩
  have hbound : ∃ B : ℝ, ∀ s ∈ Icc (t - b ^ 2) t, ∀ x : M,
      normSq0S (I := I₃) (S.base.metric s) x 4 (S.base.rm04 s x) ≤ B := by
    simpa only [hb2, sub_self] using (show ∃ B, ∀ s ∈ Icc 0 t, ∀ x : M,
      normSq0S (I := I₃) (S.base.metric s) x 4 (S.base.rm04 s x) ≤ B from ⟨B, hB⟩)
  have joined := lCost_le_join_on_carrier_of_bounded_rm S hS t b ha hab α β
    hα hβ.contMDiffOn (hαq.trans hq.symm) hback hbound
  have hstart : α 0 = p := lRegularizedCurve_zero S t p Z
  rw [hstart, hy, hb2] at joined
  change lCost S t p y t / (2*b) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
  calc
    lCost S t p y t ≤ 3 * a + b * δ * (K + (D / δ) ^ 2) :=
      joined.trans (add_le_add hfirst hsecond)
    _ ≤ 3 * b + b * δ * (K + (D / δ) ^ 2) := by linarith
    _ = (3 / 2 + T * K / 4 + D ^ 2 / T) * (2*b) := by
      dsimp [δ]
      field_simp [hT.ne']
      ring

open DifferentialGeometry.Integral.Measure

/-- The initial reduced volume has a positive lower bound uniform in the
observation point and in the observation time between T/2 and T. -/
theorem initial_reduced_volume_lower
    (S : SolutionOn (I := I₃) (M := M) J) (hS : IsSolutionOn S)
    {T t K D : ℝ} (hT : 0 < T) (ht : T / 2 < t) (htT : t ≤ T) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hcarrier : Icc 0 t ⊆ J.carrier) (hregular : Ioc 0 t ⊆ J.regular)
    (hbounded : ∃ B : ℝ, ∀ s ∈ Icc 0 t, ∀ x : M,
      normSq0S (I := I₃) (S.base.metric s) x 4 (S.base.rm04 s x) ≤ B)
    (hRic : ∀ s ∈ Ioo 0 (T / 2), ∀ x : M, ∀ v : TangentSpace I₃ x,
      0 ≤ S.ricciAt s x (vec2 v v))
    (hR : ∀ s ∈ Icc 0 (T / 2), ∀ x : M, S.scalar s x ≤ K)
    (hdiam : ∀ q y : M, riemannianEDistOf (I := I₃) (S.base.metric 0) q y ≤ ENNReal.ofReal D)
    (p : M) :
    let μ := riemannianVolumeMeasure (I := I₃) (M := M) (S.base.metric 0)
    let L := 3 / 2 + T * K / 4 + D ^ 2 / T
    let c := μ Set.univ * ENNReal.ofReal ((4 * Real.pi * T) ^ (-(3:ℝ) / 2) * Real.exp (-L))
    0 < c ∧ c ≤ DifferentialGeometry.PDE.RicciFlow.redVolume S t p t := by
  dsimp only
  let μ := riemannianVolumeMeasure (I := I₃) (M := M) (S.base.metric 0)
  let L := 3 / 2 + T * K / 4 + D ^ 2 / T
  have ht0 := (half_pos hT).trans ht
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric 0)
  have hvol : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨p, mem_univ _⟩
  refine ⟨ENNReal.mul_pos_iff.mpr ⟨hvol, ENNReal.ofReal_pos.mpr (mul_pos
    (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))⟩, ?_⟩
  have hv := redVolume_set_lower S t p t L ht0 MeasurableSet.univ (fun y _ ↦
    initial_reduced_distance_le S hS hT ht hK hD hcarrier hregular hbounded hRic hR hdiam p y)
  simp only [sub_self, finrank_euclideanSpace_fin, Nat.cast_ofNat] at hv
  apply le_trans _ hv
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left htT (by positivity)) (by norm_num)) (Real.exp_pos _).le

end RicciFlow.ReducedVolume
