/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Geometry.Integration.RicciFlow
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Actual reversed scalar L2 mass variation -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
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

private lemma mulOp_inner (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f h : Lp ℝ 2 μ) :
    ⟪mulOp φ hm hb f,h⟫_ℝ = ∫ x, φ x * (f x * h x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae φ hm hb f] with x hx
  simp only [Real.inner_apply,hx]
  ring

end Multiplication

private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht

private lemma derivative_of_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (J R : Icc lo hi → Y) (hR : Continuous R)
    (hftc : ∀ (s t : Icc lo hi), J t - J s = ∫ r in (s : ℝ)..(t : ℝ), R (projIcc lo hi hlt.le r))
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r => J (projIcc lo hi hlt.le r)) (R ⟨t,ht⟩) (Icc lo hi) t := by
  have hc := hR.comp (continuous_projIcc (h := hlt.le))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (J ⟨lo,left_mem_Icc.mpr hlt.le⟩)
  simp only [Function.comp_apply,projIcc_of_mem hlt.le ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [projIcc_of_mem hlt.le hr]
  have he := hftc ⟨lo,left_mem_Icc.mpr hlt.le⟩ ⟨r,hr⟩
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)


private def weightedForm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (mulOp φ hm hb)

private lemma weightedForm_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f b : Lp ℝ 2 μ) :
    Integrable (fun x => φ x * (f x * b x)) μ ∧
    weightedForm φ hm hb f b = ∫ x, φ x * (f x * b x) ∂μ := by
  refine ⟨((Lp.memLp f).integrable_mul (Lp.memLp b)).bdd_mul hm
    (ae_of_all _ hb), mulOp_inner φ hm hb f b⟩

private lemma weightedForm_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f b : Lp ℝ 2 μ) :
    |weightedForm φ hm hb f b| ≤ B * ‖f‖ * ‖b‖ := by
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (mulLp_bound φ hm hb f) (norm_nonneg b))

private lemma coefficient_continuous {X P : Type*} [MeasurableSpace X]
    [TopologicalSpace P] [FirstCountableTopology P] {μ : Measure X} (φ : P → X → ℝ) {B : ℝ}
    (hm : ∀ t, AEStronglyMeasurable (φ t) μ) (hb : ∀ t x, ‖φ t x‖ ≤ B)
    (hc : ∀ x, Continuous (fun t => φ t x)) :
    Continuous (fun p : P × (Lp ℝ 2 μ × Lp ℝ 2 μ) =>
      weightedForm (φ p.1) (hm p.1) (hb p.1) p.2.1 p.2.2) := by
  apply continuous_bilin_of_dense _ (fun t => weightedForm_bound _ (hm t) (hb t)) dense_univ
  intro f _ b _
  simp_rw [(weightedForm_pair _ (hm _) (hb _) _ _).2]
  apply continuous_of_dominated (bound := fun x => B * ‖f x * b x‖)
  · intro t
    exact (hm t).mul ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable b))
  · intro t
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t x) (norm_nonneg _)
  · exact ((Lp.memLp f).integrable_mul (Lp.memLp b)).norm.const_mul B
  · exact ae_of_all _ fun x => (hc x).mul continuous_const

private lemma coefficient_ftc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T B BR : ℝ} (hT : 0 < T) (ρ σ : ℝ → X → ℝ)
    (hm : ∀ t, AEStronglyMeasurable (ρ t) μ)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (σ t) μ)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖ρ t x‖ ≤ B)
    (hbr : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖σ t x‖ ≤ BR)
    (hc : ∀ x, ContinuousOn (fun t => ρ t x) (Icc (0 : ℝ) T))
    (hsc : ∀ x, ContinuousOn (fun t => σ t x) (Icc (0 : ℝ) T))
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun r => ρ r x) (σ t x) t)
    (f b : Lp ℝ 2 μ) (s t : Icc (0 : ℝ) T) :
    (∫ x, ρ t x * (f x * b x) ∂μ) - (∫ x, ρ s x * (f x * b x) ∂μ) =
      ∫ r in (s : ℝ)..(t : ℝ), ∫ x,
        σ (projIcc 0 T hT.le r) x * (f x * b x) ∂μ := by
  let F (r : ℝ) := ∫ x, ρ r x * (f x * b x) ∂μ
  let G (r : ℝ) := ∫ x, σ (projIcc 0 T hT.le r) x * (f x * b x) ∂μ
  have hprod := (Lp.memLp f).integrable_mul (Lp.memLp b)
  have hFc : ContinuousOn F (Icc (0 : ℝ) T) := by
    apply continuousOn_of_dominated (bound := fun x => B * ‖f x * b x‖)
    · intro r _
      exact (hm r).mul hprod.aestronglyMeasurable
    · intro r hr
      exact ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb r hr x) (norm_nonneg _)
    · exact hprod.norm.const_mul B
    · exact ae_of_all _ fun x => (hc x).mul continuousOn_const
  have hGc : Continuous G := by
    apply continuous_of_dominated (bound := fun x => BR * ‖f x * b x‖)
    · intro r
      exact (hs _ (projIcc 0 T hT.le r).property).mul hprod.aestronglyMeasurable
    · intro r
      exact ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbr _ (projIcc 0 T hT.le r).property x) (norm_nonneg _)
    · exact hprod.norm.const_mul BR
    · exact ae_of_all _ fun x =>
        ((hsc x).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          (fun r => (projIcc 0 T hT.le r).property)).mul continuous_const
  have hFd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) : HasDerivAt F (G r) r := by
    have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun r x => ρ r x * (f x * b x))
      (F' := fun r x => σ r x * (f x * b x))
      (bound := fun x => BR * ‖f x * b x‖) (isOpen_Ioo.mem_nhds hr)
      (Eventually.of_forall fun r => (hm r).mul hprod.aestronglyMeasurable)
      (hprod.bdd_mul (hm r) (ae_of_all _ (hb r (Ioo_subset_Icc_self hr))))
      ((hs r (Ioo_subset_Icc_self hr)).mul hprod.aestronglyMeasurable)
      (ae_of_all _ fun x u hu => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbr u (Ioo_subset_Icc_self hu) x) (norm_nonneg _))
      (hprod.norm.const_mul BR)
      (ae_of_all _ fun x u hu => (hd u hu x).mul_const (f x * b x))
    simpa only [G, projIcc_of_mem hT.le (Ioo_subset_Icc_self hr)] using hh.2
  have hh (a b : Icc (0 : ℝ) T) (hab : (a : ℝ) ≤ b) :
      F b - F a = ∫ r in (a : ℝ)..(b : ℝ), G r := by
    apply Eq.symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hFc.mono (Icc_subset_Icc a.property.1 b.property.2))
    · intro r hr
      exact hFd r ⟨lt_of_le_of_lt a.property.1 hr.1, lt_of_lt_of_le hr.2 b.property.2⟩
    · exact hGc.intervalIntegrable _ _
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact hh s t hst
  · rw [intervalIntegral.integral_symm, ← hh t s hts]
    ring


private lemma bilinear_variation_of_ftc {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T V W : ℝ} (hT : 0 < T)
    (J R : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (Y × Y) => R p.1 p.2.1 p.2.2))
    (hJb : ∀ t f b, |J t f b| ≤ V * ‖f‖ * ‖b‖)
    (hRb : ∀ t f b, |R t f b| ≤ W * ‖f‖ * ‖b‖)
    (hSym : ∀ t f b, R t f b = R t b f)
    (hftc : ∀ f b s t, J t f b - J s f b =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) f b) :
    (∀ (f b : Y) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) f b) (R ⟨t, ht⟩ f b)
        (Icc (0 : ℝ) T) t) ∧
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ t f b, |J t f b| ≤ A * ‖f‖ * ‖b‖ ∧ |R t f b| ≤ A * ‖f‖ * ‖b‖ ∧
        R t f b = R t b f) ∧
      ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)| := by
  let K := Icc (0 : ℝ) T
  let pt := projIcc 0 T hT.le
  constructor
  · intro f b t ht
    have hc : Continuous (fun t => R t f b) :=
      hRc.comp ((continuous_id : Continuous (fun t : K => t)).prodMk
        (continuous_const (y := (f, b))))
    exact derivative_of_ftc hT (fun t => J t f b) (fun t => R t f b) hc (hftc f b) t ht
  · let A := max 1 (max V W)
    have hA : 1 ≤ A := le_max_left _ _
    have hVA : V ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hRA : W ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨A, hA, ?_, ?_⟩
    · intro t f b
      refine ⟨(hJb t f b).trans ?_, (hRb t f b).trans ?_, ?_⟩
      · gcongr
      · gcongr
      · exact hSym t f b
    · intro s t
      apply ContinuousLinearMap.opNorm_le_bound₂ _
        (mul_nonneg (zero_le_one.trans hA) (abs_nonneg _))
      intro f b
      change ‖J t f b - J s f b‖ ≤ _
      rw [hftc]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r => R (pt r) f b) (C := A * ‖f‖ * ‖b‖)
        (a := (s : ℝ)) (b := (t : ℝ)) (fun r _ => by
          rw [Real.norm_eq_abs]
          exact (hRb (pt r) f b).trans (by gcongr))
      convert hh using 1; ring

private lemma coefficient_mass_variation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T V W : ℝ} (hT : 0 < T) (ρ σ : ℝ → X → ℝ)
    (hρm : ∀ t, AEStronglyMeasurable (ρ t) μ)
    (hρb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖ρ t x‖ ≤ V)
    (hσb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖σ t x‖ ≤ W)
    (hσm : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (σ t) μ)
    (hρc : ∀ x, ContinuousOn (fun t => ρ t x) (Icc (0 : ℝ) T))
    (hσc : ∀ x, ContinuousOn (fun t => σ t x) (Icc (0 : ℝ) T))
    (hρd : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun r => ρ r x) (σ t x) t)
    (J : Icc (0 : ℝ) T → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ)
    (hJ : ∀ (t : Icc (0 : ℝ) T) (f b : Lp ℝ 2 μ),
      J t f b = ∫ x, ρ t x * (f x * b x) ∂μ) :
    let K := Icc (0 : ℝ) T
    let pt := projIcc 0 T hT.le
    let L := Lp ℝ 2 μ
    ∃ R : K → L →L[ℝ] L →L[ℝ] ℝ,
      (∀ (t : K) (f b : L), R t f b = ∫ x, σ t x * (f x * b x) ∂μ) ∧
      Continuous (fun p : K × (L × L) => R p.1 p.2.1 p.2.2) ∧
      (∀ (f b : L) (s t : K),
        J t f b - J s f b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) f b) ∧
      (∀ (f b : L) (t : ℝ) (ht : t ∈ K),
        HasDerivWithinAt (fun r => J (pt r) f b) (R ⟨t, ht⟩ f b) K t) ∧
      ∃ A : ℝ, 1 ≤ A ∧
        (∀ (t : K) (f b : L),
          |J t f b| ≤ A * ‖f‖ * ‖b‖ ∧ |R t f b| ≤ A * ‖f‖ * ‖b‖ ∧
          R t f b = R t b f) ∧
        ∀ (s t : K), ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)| := by
  intro K pt L
  let R (t : K) : L →L[ℝ] L →L[ℝ] ℝ :=
    weightedForm (σ t) (hσm t t.property) (hσb t t.property)
  have hR (t : K) (f b : L) :
      R t f b = ∫ x, σ t x * (f x * b x) ∂μ :=
    (weightedForm_pair _ (hσm t t.property) (hσb t t.property) f b).2
  have hJb (t : K) (f b : L) : |J t f b| ≤ V * ‖f‖ * ‖b‖ := by
    rw [hJ, ← (weightedForm_pair _ (hρm t) (hρb t t.property) f b).2]
    exact weightedForm_bound _ _ _ _ _
  have hRb (t : K) (f b : L) : |R t f b| ≤ W * ‖f‖ * ‖b‖ :=
    weightedForm_bound _ _ _ _ _
  have hRc : Continuous (fun p : K × (L × L) => R p.1 p.2.1 p.2.2) := by
    apply coefficient_continuous (fun t : K => σ t) (fun t => hσm t t.property)
      (fun t => hσb t t.property)
    intro x
    exact (hσc x).comp_continuous continuous_subtype_val (fun t => t.property)
  have hftc (f b : L) (s t : K) :
      J t f b - J s f b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) f b := by
    rw [hJ, hJ]
    simp_rw [hR]
    exact coefficient_ftc hT ρ σ hρm hσm hρb hσb hρc hσc hρd f b s t
  have hSym (t : K) (f b : L) : R t f b = R t b f := by
    rw [hR, hR]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  exact ⟨R, hR, hRc, hftc, bilinear_variation_of_ftc hT J R hRc hJb hRb hSym hftc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma reversed_density_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let μ := riemannianVolumeMeasure I M q
    let ρ := fun t x => riemannianVolumeDensity q (g t) x
    let σ := fun t x => metricScalarAt (g t) x * ρ t x
    let V := Real.sqrt (C ^ Module.finrank ℝ E)
    (∀ t, AEStronglyMeasurable (ρ t) μ) ∧
    (∀ t ∈ K, ∀ x, ‖ρ t x‖ ≤ V) ∧
    (∀ t ∈ K, ∀ x, ‖σ t x‖ ≤ KS * V) ∧
    (∀ t ∈ K, AEStronglyMeasurable (σ t) μ) ∧
    (∀ x, ContinuousOn (fun t => ρ t x) K) ∧
    (∀ x, ContinuousOn (fun t => σ t x) K) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun r => ρ r x) (σ t x) t) := by
  intro q g K μ ρ σ V
  have hρm (t : ℝ) : AEStronglyMeasurable (ρ t) μ :=
    (riemannianVolumeDensity_contMDiff q (g t)).continuous.aestronglyMeasurable
  have hρb (t : ℝ) (ht : t ∈ K) (x : M) : ‖ρ t x‖ ≤ V := by
    rw [Real.norm_eq_abs, abs_of_pos (riemannianVolumeDensity_pos q (g t) x)]
    exact riemannianVolumeDensity_le_of_inner_le q (g t)
      (zero_lt_one.trans_le (hb t ht).1) x (fun v => ((hb t ht).2 x (mem_univ x) v).2)
  have hσb (t : ℝ) (ht : t ∈ K) (x : M) : ‖σ t x‖ ≤ KS * V := by
    exact (norm_mul _ _).le.trans (mul_le_mul (hSc t ht x) (hρb t ht x)
      (norm_nonneg _) hKS)
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  let G : MetricConnectionFamilyOn (I := I) (M := M) Drev := {
    metric := g
    connection := fun t =>
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (g t)
    metricCompatible := fun t =>
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
        (g t) }
  have hρc : ContinuousOn (fun p : ℝ × M => ρ p.1 p.2) (K ×ˢ univ) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn (G := G) hg q).continuousOn.mono
      (prod_mono hreg Subset.rfl)
  have hσc : ContinuousOn (fun p : ℝ × M => σ p.1 p.2) (K ×ˢ univ) :=
    (hg.metricScalar_continuousOn.mono (prod_mono hreg Subset.rfl)).mul hρc
  have slice {φ : ℝ → M → ℝ}
      (hc : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (K ×ˢ univ))
      (t : ℝ) (ht : t ∈ K) : Continuous (φ t) := by
    rw [← continuousOn_univ]
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hσm (t : ℝ) (ht : t ∈ K) : AEStronglyMeasurable (σ t) μ :=
    (slice hσc t ht).aestronglyMeasurable
  have timeSlice {φ : ℝ → M → ℝ}
      (hc : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (K ×ˢ univ)) (x : M) :
      ContinuousOn (fun t => φ t x) K :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ x⟩)
  have hρd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : M) :
      HasDerivAt (fun r => ρ r x) (σ t x) t := by
    have hd := (hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q
      (hreg t (Ioo_subset_Icc_self ht)) x).scomp t
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))
    change HasDerivAt (fun r => ρ r x) _ t at hd
    exact hd.congr_deriv (by
      simp only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub, neg_smul, one_smul]
      dsimp [σ, ρ, g]
      simp only [SolutionOn.family_metric]
      ring)
  exact ⟨hρm, hρb, hσb, hσm, timeSlice hρc, timeSlice hσc, hρd⟩

omit [SigmaCompactSpace M] in
private lemma scalar_slice {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) : Continuous (metricScalarAt (S.family.metric t)) := by
  have hc := hS.smoothMetric.metricScalar_continuousOn
  have hf : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
  have hm : MapsTo (fun x : M => (t, x)) univ (D.regular ×ˢ (univ : Set M)) :=
    fun _ _ => ⟨ht, mem_univ _⟩
  have hh := hc.comp hf.continuousOn hm
  exact continuousOn_univ.mp hh

/-- The actual reversed scalar mass has its curvature-volume rate on native L2. -/
theorem reversed_scalarL2_mass_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M q)
    let J := scalarL2MetricFamilyMass q g hb
    ∃ R : K → L →L[ℝ] L →L[ℝ] ℝ,
      (∀ (t : K) (f b : L),
        Integrable (fun x => metricScalarAt (g t) x * (f x * b x))
          (riemannianVolumeMeasure I M (g t)) ∧
        R t f b = ∫ x, metricScalarAt (g t) x * (f x * b x)
          ∂riemannianVolumeMeasure I M (g t)) ∧
      (∀ (t : K) (a b : TensorH1Compl q 0 0),
        J t (scalarH1ToL2 q a) (scalarH1ToL2 q b) = scalarMetricFamilyMass q g hb t a b) ∧
      Continuous (fun p : K × (L × L) => R p.1 p.2.1 p.2.2) ∧
      (∀ (f b : L) (s t : K),
        J t f b - J s f b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) f b) ∧
      (∀ (f b : L) (t : ℝ) (ht : t ∈ K),
        HasDerivWithinAt (fun r => J (pt r) f b) (R ⟨t, ht⟩ f b) K t) ∧
      ∃ A : ℝ, 1 ≤ A ∧
        (∀ (t : K) (f b : L),
          |J t f b| ≤ A * ‖f‖ * ‖b‖ ∧ |R t f b| ≤ A * ‖f‖ * ‖b‖ ∧
          R t f b = R t b f) ∧
        ∀ (s t : K), ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)| := by
  intro q g K pt L J
  let μ := riemannianVolumeMeasure I M q
  let ρ (t : ℝ) (x : M) := riemannianVolumeDensity q (g t) x
  let σ (t : ℝ) (x : M) := metricScalarAt (g t) x * ρ t x
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  obtain ⟨hρm, hρb, hσb, hσm, hρc, hσc, hρd⟩ :=
    reversed_density_data S hS hKS hreg hb hSc
  have hJ (t : K) (f b : L) :
      J t f b = ∫ x, ρ t x * (f x * b x) ∂μ := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t f b).2,
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)]
    rfl
  obtain ⟨R, hR, hRc, hftc, hd, hbound⟩ :=
    coefficient_mass_variation hT ρ σ hρm hρb hσb hσm hρc hσc hρd J hJ
  refine ⟨R, ?_, ?_, hRc, hftc, hd, hbound⟩
  · intro t f b
    have hmoving := (scalarL2MetricFamilyMass_pair q g hb t f b).1
    have hscalar : AEStronglyMeasurable (metricScalarAt (g t))
        (riemannianVolumeMeasure I M (g t)) :=
      (scalar_slice S hS (hreg t t.property)).aestronglyMeasurable
    refine ⟨hmoving.bdd_mul hscalar (ae_of_all _ (hSc t t.property)), ?_⟩
    rw [hR, integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [σ, ρ]; ring
  · intro t a b
    rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
    change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
      (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
    simp only [Real.inner_apply, ha, hb]

end DifferentialGeometry.PDE.RicciFlow
