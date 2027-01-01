/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinMassDual
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Inverting the physical moving-volume scalar mass

The positive volume density gives a continuous linear equivalence from fixed
physical scalar L² to its dual. Strong evaluation continuity recovers weak
physical trajectories from their bounded weakly continuous mass functionals.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section Multiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma mul_mem (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    MemLp (fun x => φ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hm.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private def mulLp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (mul_mem φ hm hb f).toLp _

private lemma mulLp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulLp φ hm hb f =ᵐ[μ] fun x => φ x * f x := MemLp.coeFn_toLp _

private lemma mulLp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    ‖mulLp φ hm hb f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae φ hm hb f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private def mulOp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous {
    toFun := mulLp φ hm hb
    map_add' := by
      intro f h
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (f+h),mulLp_ae φ hm hb f,
        mulLp_ae φ hm hb h,Lp.coeFn_add f h,
        Lp.coeFn_add (mulLp φ hm hb f) (mulLp φ hm hb h)] with x h1 h2 h3 h4 h5
      simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (c • f),mulLp_ae φ hm hb f,
        Lp.coeFn_smul c f,Lp.coeFn_smul c (mulLp φ hm hb f)] with x h1 h2 h3 h4
      simp only [h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,RingHom.id_apply]
      ring } B (mulLp_bound φ hm hb)

private lemma mulOp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulOp φ hm hb f =ᵐ[μ] fun x => φ x * f x := mulLp_ae φ hm hb f

private lemma mulOp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) : ‖mulOp φ hm hb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

private lemma mulOp_inverse (φ ψ : X → ℝ)
    (hm : AEStronglyMeasurable φ μ) (hn : AEStronglyMeasurable ψ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (hc : ∀ x, ‖ψ x‖ ≤ B)
    (he : ∀ x, φ x * ψ x = 1) (f : Lp ℝ 2 μ) :
    mulOp φ hm hb (mulOp ψ hn hc f) = f := by
  apply Lp.ext
  filter_upwards [mulOp_ae φ hm hb (mulOp ψ hn hc f), mulOp_ae ψ hn hc f] with x hx hy
  rw [hx,hy,← mul_assoc,he x,one_mul]

private lemma mulOp_inner (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f h : Lp ℝ 2 μ) :
    ⟪mulOp φ hm hb f,h⟫_ℝ = ∫ x, φ x * (f x * h x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae φ hm hb f] with x hx
  simp only [Real.inner_apply,hx]
  ring

private lemma mulOp_continuous {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (φ : P → X → ℝ) (hm : ∀ t, AEStronglyMeasurable (φ t) μ)
    {B : ℝ} (hb : ∀ t x, ‖φ t x‖ ≤ B)
    (hc : ∀ x, Continuous (fun t => φ t x)) (f : Lp ℝ 2 μ) :
    Continuous (fun t => mulOp (φ t) (hm t) (hb t) f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let A := fun t => mulOp (φ t) (hm t) (hb t) f
  have he (t) : ‖A t - A s‖^2 = ∫ x, ((φ t x - φ s x) * f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A t) (A s),mulOp_ae (φ t) (hm t) (hb t) f,
      mulOp_ae (φ s) (hm s) (hb s) f] with x hx hy hz
    change (A t : X → ℝ) x = _ at hy
    change (A s : X → ℝ) x = _ at hz
    simp only [Real.inner_apply,hx,Pi.sub_apply,hy,hz]
    ring
  have hi : Tendsto (fun t => ∫ x, ((φ t x - φ s x) * f x)^2 ∂μ)
      (𝓝 s) (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B)^2 * (f x)^2)
    · exact Eventually.of_forall fun t => (((hm t).sub (hm s)).mul
        (Lp.aestronglyMeasurable f)).pow 2
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hh := (norm_sub_le (φ t x) (φ s x)).trans (add_le_add (hb t x) (hb s x))
      rw [Real.norm_eq_abs] at hh
      rw [← sq_abs (φ t x - φ s x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    · exact (Lp.memLp f).integrable_sq.const_mul _
    · exact ae_of_all _ fun x => by simpa using
        ((((hc x).tendsto s).sub (tendsto_const_nhds (x := φ s x))).mul
          (tendsto_const_nhds (x := f x))).pow 2
  have hs : Tendsto (fun t => ‖A t-A s‖^2) (𝓝 s) (𝓝 0) := by
    simpa only [← he,integral_zero] using hi
  have hn : Tendsto (fun t => ‖A t-A s‖) (𝓝 s) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr hn

end Multiplication

private lemma joint_apply {P V W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : P → V →L[ℝ] W) {B : ℝ} (hb : ∀ t, ‖A t‖ ≤ B)
    (hc : ∀ f, Continuous (fun t => A t f)) :
    Continuous (fun p : P × V => A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have he : Tendsto (fun q : P × V => B * ‖q.2-p.2‖) (𝓝 p) (𝓝 0) := by
    have hh : Continuous (fun q : P × V => B * ‖q.2-p.2‖) := by fun_prop
    simpa using hh.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × V => A q.1 q.2 - A q.1 p.2) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro q
    rw [← map_sub]
    exact (A q.1).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hb q.1) (norm_nonneg _))
  have ht := ((hc p.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht


private lemma weak_pair_continuous {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ell : P → V →L[ℝ] ℝ) {Q : ℝ} (hb : ∀ t, ‖ell t‖ ≤ Q)
    (hc : ∀ b, Continuous (fun t => ell t b)) (v : P → V) (hv : Continuous v) :
    Continuous (fun t => ell t (v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have he : Tendsto (fun t => Q * ‖v t-v s‖) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Q)).mul
      ((hv.tendsto s).sub (tendsto_const_nhds (x := v s))).norm
  have hd : Tendsto (fun t => ell t (v t)-ell t (v s)) (𝓝 s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro t
    rw [← map_sub]
    exact (ell t).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
  change Tendsto _ (𝓝 s) (𝓝 _)
  simpa using hd.add ((hc (v s)).tendsto s)

private lemma weak_inverse_continuous {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : P → V ≃L[ℝ] (V →L[ℝ] ℝ))
    (hc : Continuous (fun p : P × (V →L[ℝ] ℝ) => (J p.1).symm p.2))
    (hs : ∀ t a b, J t a b = J t b a)
    (ell : P → V →L[ℝ] ℝ) {Q : ℝ} (hb : ∀ t, ‖ell t‖ ≤ Q)
    (he : ∀ b, Continuous (fun t => ell t b)) (b : V) :
    Continuous (fun t => ⟪(J t).symm (ell t),b⟫_ℝ) := by
  let v : P → V := fun t => (J t).symm (InnerProductSpace.toDual ℝ V b)
  have hv : Continuous v := hc.comp (continuous_id.prodMk continuous_const)
  have hh (t : P) : ⟪(J t).symm (ell t),b⟫_ℝ = ell t (v t) := by
    have hvJ : J t (v t) = InnerProductSpace.toDual ℝ V b := (J t).apply_symm_apply _
    calc
      ⟪(J t).symm (ell t),b⟫_ℝ = ⟪b,(J t).symm (ell t)⟫_ℝ := real_inner_comm _ _
      _ = J t (v t) ((J t).symm (ell t)) := by
        rw [hvJ,InnerProductSpace.toDual_apply_apply]
      _ = J t ((J t).symm (ell t)) (v t) := hs t _ _
      _ = ell t (v t) := by rw [(J t).apply_symm_apply]
  exact (weak_pair_continuous ell hb he v hv).congr (fun t => (hh t).symm)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g₀ : SmoothRiemannianMetric I M)
variable (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
variable (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
local notation "K" => Icc lo hi
local notation "L" => Lp ℝ 2 (riemannianVolumeMeasure I M g₀)

include hb in
private lemma rho_bound (t : K) (x : M) :
    ‖riemannianVolumeDensity g₀ (g t) x‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E) := by
  rw [Real.norm_eq_abs,abs_of_pos (riemannianVolumeDensity_pos _ _ _)]
  exact riemannianVolumeDensity_le_of_inner_le g₀ (g t)
    (lt_of_lt_of_le zero_lt_one (hb t t.property).1) x
    (fun v => ((hb t t.property).2 x (mem_univ x) v).2)

include hb in
private lemma rho_inv_bound (t : K) (x : M) :
    ‖riemannianVolumeDensity (g t) g₀ x‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E) := by
  rw [Real.norm_eq_abs,abs_of_pos (riemannianVolumeDensity_pos _ _ _)]
  exact riemannianVolumeDensity_le_of_inner_le (g t) g₀
    (lt_of_lt_of_le zero_lt_one (hb t t.property).1) x
    (fun v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2)

private def densityMul (t : K) : L →L[ℝ] L :=
  mulOp (riemannianVolumeDensity g₀ (g t))
    (riemannianVolumeDensity_contMDiff _ _).continuous.aestronglyMeasurable
    (rho_bound g₀ g hb t)

private def densityInv (t : K) : L →L[ℝ] L :=
  mulOp (riemannianVolumeDensity (g t) g₀)
    (riemannianVolumeDensity_contMDiff _ _).continuous.aestronglyMeasurable
    (rho_inv_bound g₀ g hb t)

private def densityEquiv (t : K) : L ≃L[ℝ] L where
  toFun := densityMul g₀ g hb t
  invFun := densityInv g₀ g hb t
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := mulOp_inverse _ _ _ _ _ _ (riemannianVolumeDensity_mul_swap (g t) g₀)
  right_inv := mulOp_inverse _ _ _ _ _ _ (riemannianVolumeDensity_mul_swap g₀ (g t))
  continuous_toFun := (densityMul g₀ g hb t).continuous
  continuous_invFun := (densityInv g₀ g hb t).continuous

/-- The physical moving-volume mass isomorphism on fixed scalar L². -/
def scalarMetricMassEquiv (t : K) : L ≃L[ℝ] (L →L[ℝ] ℝ) :=
  (densityEquiv g₀ g hb t).trans (InnerProductSpace.toDual ℝ L).toContinuousLinearEquiv

/-- The mass isomorphism evaluates to the actual moving-volume integral. -/
theorem scalarMetricMassEquiv_pair (t : K) (f b : L) :
    Integrable (fun x => f x * b x) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricMassEquiv g₀ g hb t f b =
      ∫ x, f x * b x ∂riemannianVolumeMeasure I M (g t) ∧
    scalarMetricMassEquiv g₀ g hb t f b = scalarL2MetricFamilyMass g₀ g hb t f b := by
  have he : scalarMetricMassEquiv g₀ g hb t f b =
      ∫ x, f x * b x ∂riemannianVolumeMeasure I M (g t) := by
    change ⟪densityMul g₀ g hb t f,b⟫_ℝ = _
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g₀ (g t)]
    exact mulOp_inner _ _ _ f b
  exact ⟨(scalarL2MetricFamilyMass_pair g₀ g hb t f b).1, he,
    he.trans (scalarL2MetricFamilyMass_pair g₀ g hb t f b).2.symm⟩

private lemma density_bounds (t : K) :
    ‖densityMul g₀ g hb t‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E) ∧
    ‖densityInv g₀ g hb t‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E) :=
  ⟨mulOp_bound _ _ (Real.sqrt_nonneg _) _,mulOp_bound _ _ (Real.sqrt_nonneg _) _⟩

/-- Both physical mass operators obey the same geometry-only bound. -/
theorem scalarMetricMassEquiv_bounds (t : K) :
    ‖(scalarMetricMassEquiv g₀ g hb t).toContinuousLinearMap‖ ≤
      Real.sqrt (C ^ Module.finrank ℝ E) ∧
    ‖(scalarMetricMassEquiv g₀ g hb t).symm.toContinuousLinearMap‖ ≤
      Real.sqrt (C ^ Module.finrank ℝ E) := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    change ‖InnerProductSpace.toDual ℝ L (densityMul g₀ g hb t f)‖ ≤ _
    rw [(InnerProductSpace.toDual ℝ L).norm_map]
    exact (densityMul g₀ g hb t).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (density_bounds g₀ g hb t).1 (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro ell
    change ‖densityInv g₀ g hb t ((InnerProductSpace.toDual ℝ L).symm ell)‖ ≤ _
    have hh := (densityInv g₀ g hb t).le_opNorm ((InnerProductSpace.toDual ℝ L).symm ell) |>.trans
      (mul_le_mul_of_nonneg_right (density_bounds g₀ g hb t).2 (norm_nonneg _))
    simpa only [(InnerProductSpace.toDual ℝ L).symm.norm_map] using hh

private lemma density_continuity {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) :
    (∀ x, Continuous (fun t : K => riemannianVolumeDensity g₀ (g t) x)) ∧
    (∀ x, Continuous (fun t : K => riemannianVolumeDensity (g t) g₀ x)) := by
  let G : MetricConnectionFamilyOn (I := I) (M := M) D := {
    metric := g
    connection := fun t => Geometry.Connection.leviCivitaConnectionOfMetric (g t)
    metricCompatible := fun t =>
      Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  constructor
  · intro x
    apply (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := G) hg g₀).continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun t => ⟨hKD t.property,mem_univ x⟩)
  · intro x
    apply (riemannianVolumeDensity_swap_contMDiffOn_of_metricFamilySmoothOn
      (G := G) hg g₀).continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun t => ⟨hKD t.property,mem_univ x⟩)

private lemma density_mul_joint {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) : Continuous (fun p : K × L => densityMul g₀ g hb p.1 p.2) :=
  joint_apply (densityMul g₀ g hb) (fun t => (density_bounds g₀ g hb t).1)
    (fun f => mulOp_continuous _ _ (rho_bound g₀ g hb)
      (density_continuity g₀ g hg hKD).1 f)

private lemma density_inv_joint {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) : Continuous (fun p : K × L => densityInv g₀ g hb p.1 p.2) :=
  joint_apply (densityInv g₀ g hb) (fun t => (density_bounds g₀ g hb t).2)
    (fun f => mulOp_continuous _ _ (rho_inv_bound g₀ g hb)
      (density_continuity g₀ g hg hKD).2 f)

/-- Strong joint evaluation continuity of the physical mass map and its inverse. -/
theorem scalarMetricMassEquiv_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) :
    Continuous (fun p : K × L => scalarMetricMassEquiv g₀ g hb p.1 p.2) ∧
    Continuous (fun p : K × (L →L[ℝ] ℝ) => (scalarMetricMassEquiv g₀ g hb p.1).symm p.2) := by
  constructor
  · change Continuous (fun p : K × L =>
      InnerProductSpace.toDual ℝ L (densityMul g₀ g hb p.1 p.2))
    exact (InnerProductSpace.toDual ℝ L).continuous.comp (density_mul_joint g₀ g hb hg hKD)
  · change Continuous (fun p : K × (L →L[ℝ] ℝ) =>
      densityInv g₀ g hb p.1 ((InnerProductSpace.toDual ℝ L).symm p.2))
    have hR : Continuous (fun p : K × (L →L[ℝ] ℝ) =>
        (InnerProductSpace.toDual ℝ L).symm p.2) :=
      (InnerProductSpace.toDual ℝ L).symm.continuous.comp continuous_snd
    have hT : Continuous (fun p : K × (L →L[ℝ] ℝ) =>
        (p.1,(InnerProductSpace.toDual ℝ L).symm p.2)) :=
      continuous_fst.prodMk hR
    exact Continuous.comp
      (g := fun p : K × L => densityInv g₀ g hb p.1 p.2)
      (f := fun p : K × (L →L[ℝ] ℝ) =>
        (p.1,(InnerProductSpace.toDual ℝ L).symm p.2))
      (density_inv_joint g₀ g hb hg hKD) hT

/-- The actual mass isomorphism recovers a uniformly bounded weak physical L²
trajectory, including its original initial value and common almost-everywhere class. -/
theorem scalarMetricMassInverse [I.Boundaryless]
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g) (hlt : lo < hi)
    (hKD : K ⊆ D.regular) :
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s : K := ⟨lo,le_rfl,hlt.le⟩
  ∃ N : ℝ, 1 ≤ N ∧
    ∃ J : K → (L ≃L[ℝ] (L →L[ℝ] ℝ)),
      (∀ t, ‖(J t).toContinuousLinearMap‖ ≤ N ∧
        ‖(J t).symm.toContinuousLinearMap‖ ≤ N) ∧
      (∀ (t : K) (f b : L),
        Integrable (fun x => f x * b x) (riemannianVolumeMeasure I M (g t)) ∧
        J t f b = ∫ x, f x * b x ∂riemannianVolumeMeasure I M (g t) ∧
        J t f b = scalarL2MetricFamilyMass g₀ g hb t f b) ∧
      Continuous (fun p : K × L => J p.1 p.2) ∧
      Continuous (fun p : K × (L →L[ℝ] ℝ) => (J p.1).symm p.2) ∧
      (∀ J' : K → (L ≃L[ℝ] (L →L[ℝ] ℝ)),
        (∀ t f b, J' t f b = ∫ x, f x * b x ∂riemannianVolumeMeasure I M (g t)) → J' = J) ∧
      ∀ (ell : K → (L →L[ℝ] ℝ)) (Q : ℝ), 0 ≤ Q →
        (∀ t, ‖ell t‖ ≤ Q) →
        (∀ b : L, Continuous (fun t => ell t b)) →
        let u := fun t : K => (J t).symm (ell t)
        (∀ t, ‖u t‖ ≤ N * Q) ∧
        (∀ b : L, Continuous (fun t => ⟪u t,b⟫_ℝ)) ∧
        (∀ t b, Integrable (fun x => u t x * b x)
          (riemannianVolumeMeasure I M (g t)) ∧
          (∫ x, u t x * b x ∂riemannianVolumeMeasure I M (g t)) = ell t b) ∧
        (∀ u' : K → L,
          (∀ (t : K) b, (∫ x, u' t x * b x ∂riemannianVolumeMeasure I M (g t)) = ell t b) →
          u' = u) ∧
        (∀ f₀ : L,
          (∀ b, ell s b = ∫ x, f₀ x * b x ∂riemannianVolumeMeasure I M (g lo)) →
          u s = f₀) ∧
        (∀ Y : ℝ → L,
          (∀ b, (fun r => ell (pt r) b) =ᵐ[ν]
            (fun r => ∫ x, Y r x * b x ∂riemannianVolumeMeasure I M (g (pt r)))) →
          (fun r => u (pt r)) =ᵐ[ν] Y) := by
  classical
  let J := scalarMetricMassEquiv g₀ g hb
  let N := max 1 (Real.sqrt (C ^ Module.finrank ℝ E))
  have hN : 1 ≤ N := le_max_left _ _
  have hj (t : K) := scalarMetricMassEquiv_bounds g₀ g hb t
  have hc := scalarMetricMassEquiv_continuous g₀ g hb hg hKD
  have hp (t : K) (f b : L) := scalarMetricMassEquiv_pair g₀ g hb t f b
  have hn (t : K) : ‖(J t).toContinuousLinearMap‖ ≤ N ∧
      ‖(J t).symm.toContinuousLinearMap‖ ≤ N :=
    ⟨(hj t).1.trans (le_max_right _ _),(hj t).2.trans (le_max_right _ _)⟩
  refine ⟨N,hN,J,hn,hp,hc.1,hc.2,?_,?_⟩
  · intro J' hh
    funext t
    apply DFunLike.coe_injective
    funext f
    apply ContinuousLinearMap.ext
    intro b
    exact (hh t f b).trans (hp t f b).2.1.symm
  · intro ell Q _hQ hell hellc
    let u : K → L := fun t => (J t).symm (ell t)
    have hu (t : K) : J t (u t) = ell t := (J t).apply_symm_apply (ell t)
    have hpair (t : K) (b : L) : Integrable (fun x => u t x*b x)
        (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, u t x*b x ∂riemannianVolumeMeasure I M (g t)) = ell t b := by
      refine ⟨(hp t (u t) b).1,?_⟩
      rw [← (hp t (u t) b).2.1,hu t]
    refine ⟨?_,?_,hpair,?_,?_,?_⟩
    · intro t
      exact ((J t).symm.toContinuousLinearMap.le_opNorm (ell t)).trans
        ((mul_le_mul_of_nonneg_right (hn t).2 (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hell t) (by linarith)))
    · intro b
      apply weak_inverse_continuous J hc.2 _ ell hell hellc b
      intro t a b
      rw [(hp t a b).2.1,(hp t b a).2.1]
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_comm _ _
    · intro u' hh
      funext t
      apply (J t).injective
      rw [hu t]
      apply ContinuousLinearMap.ext
      intro b
      exact (hp t (u' t) b).2.1.trans (hh t b)
    · intro f₀ hh
      apply (J (⟨lo,le_rfl,hlt.le⟩ : K)).injective
      rw [hu]
      apply ContinuousLinearMap.ext
      intro b
      exact (hh b).trans (hp (⟨lo,le_rfl,hlt.le⟩ : K) f₀ b).2.1.symm
    · intro Y hh
      obtain ⟨v,hv,hs,hd⟩ := (exists_dense_scalarH1CountableCore g₀).2
      let d : ℕ → L := fun i => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hs i)⟩ : SmoothCcTensorH1 g₀ 0 0))
      have hDense : DenseRange d := hd.2.1
      have hAll : ∀ᵐ r ∂volume.restrict K, ∀ i,
          ell (projIcc lo hi hlt.le r) (d i) =
          ∫ x, Y r x*d i x ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)) :=
        ae_all_iff.mpr (fun i => hh (d i))
      filter_upwards [hAll] with r hr
      apply (J (projIcc lo hi hlt.le r)).injective
      rw [hu]
      apply DFunLike.coe_injective
      apply hDense.equalizer (ell _).continuous (J _ (Y r)).continuous
      funext i
      exact (hr i).trans (hp _ (Y r) (d i)).2.1.symm

end Geometry

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
