/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.RelativeProfile
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Laplacian

/-!
# Relative-error lower supports for shifted distance cutoffs

At a regular time of an actual Ricci flow, use the pinned Calabi upper support
outside the chosen base radius. A differentiable time shift whose derivative
compensates its heat-operator deficit, followed by a positive spatial scaling
and a decreasing relative-error profile, gives an actual cutoff lower support.
Both its heat operator and squared gradient are bounded by C / b^2 times the
cutoff value. All separate derivative witnesses are retained.

The input metric is complete only at the selected time; the Ricci upper bound
is needed only on the selected base ball. Connectedness is not assumed. The
conversion from extended to real distance is justified on a punctured spatial
neighborhood by positivity and the finite Calabi upper bound.

The companion theorem covers the inner constant-profile region using actual
continuity of the profile argument, and uses the same Calabi producer whenever
the argument is at least one. Global regularity and weak integration are assembled
by the geometric cutoff consumer.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem distance_pos_of_ne (g : SmoothRiemannianMetric I M) {p q : M} (hpq : p ≠ q) :
    0 < riemannianEDistOf g p q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  exact hpq (riemannianEDist_eq_zero_imp_eq p q hz)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem shifted_support_data
    (g : SmoothRiemannianMetric I M) {ρ : ℝ → M → ℝ} {σ : ℝ → ℝ}
    {t A b : ℝ} {x : M}
    (hρt : DifferentiableAt ℝ (fun s => ρ s x) t)
    (hρs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y)
    (hρg : MDiffAt (T% fun y => gradientFun g (ρ t) y) x)
    (hρsq : g.inner x (gradientFun g (ρ t) x) (gradientFun g (ρ t) x) = 1)
    (hρP : -A ≤ deriv (fun s => ρ s x) t - laplacian (LeviCivita g) g (ρ t) x)
    (hσ : DifferentiableAt ℝ σ t) (hshift : A ≤ deriv σ t) (hb : 0 < b) :
    let r : ℝ → M → ℝ := fun s y => (ρ s y + σ s) / b
    DifferentiableAt ℝ (fun s => r s x) t ∧
    (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (r t) y) ∧
    MDiffAt (T% fun y => gradientFun g (r t) y) x ∧
    (0 ≤ deriv (fun s => r s x) t - laplacian (LeviCivita g) g (r t) x) ∧
    g.inner x (gradientFun g (r t) x) (gradientFun g (r t) x) ≤ (1 / b) ^ 2 := by
  let r : ℝ → M → ℝ := fun s y => (ρ s y + σ s) / b
  have hrt : HasDerivAt (fun s => r s x)
      ((deriv (fun s => ρ s x) t + deriv σ t) / b) t :=
    (hρt.hasDerivAt.add hσ.hasDerivAt).div_const b
  let F : ℝ → ℝ := fun z => (z + σ t) / b
  have hF (z : ℝ) : HasDerivAt F (1 / b) z :=
    ((hasDerivAt_id z).add_const (σ t)).div_const b
  have hFd : Differentiable ℝ F := fun z => (hF z).differentiableAt
  have hFder : deriv F = fun _ => 1 / b := funext fun z => (hF z).deriv
  have hFdd : DifferentiableAt ℝ (deriv F) (ρ t x) := by
    rw [hFder]
    exact differentiableAt_const _
  have hrs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (r t) y := by
    filter_upwards [hρs] with y hy
    exact (hFd (ρ t y)).mdifferentiableAt.comp y hy
  have hrg : MDiffAt (T% fun y => gradientFun g (r t) y) x :=
    grad_comp_mdiffAt g (φ := F) (f := ρ t) (x := x) hFd hFdd hρs hρg
  have hlap : laplacian (LeviCivita g) g (r t) x =
      (1 / b) * laplacian (LeviCivita g) g (ρ t) x := by
    have hc := laplacian_comp_at (LeviCivita g) g
      (phi := F) (f := ρ t) (x := x) hFd hFdd hρs hρg
    change laplacian (LeviCivita g) g (r t) x = _ at hc
    simpa only [hFder, deriv_const, zero_mul, add_zero] using hc
  have hrP : 0 ≤ deriv (fun s => r s x) t - laplacian (LeviCivita g) g (r t) x := by
    rw [hrt.deriv, hlap]
    have hn : 0 ≤ deriv (fun s => ρ s x) t + deriv σ t -
        laplacian (LeviCivita g) g (ρ t) x := by
      linarith only [hρP, hshift]
    have h := div_nonneg hn hb.le
    convert h using 1
    ring
  have hrB : g.inner x (gradientFun g (r t) x) (gradientFun g (r t) x) ≤ (1 / b) ^ 2 := by
    have hg := gradientFun_comp g (φ := F) (f := ρ t) (x := x)
      (hF (ρ t x)).differentiableAt hρs.self_of_nhds
    change gradientFun g (r t) x = _ at hg
    rw [(hF (ρ t x)).deriv] at hg
    rw [hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change 1 / b * (1 / b * g.inner x
      (gradientFun g (ρ t) x) (gradientFun g (ρ t) x)) ≤ _
    rw [hρsq]
    exact le_of_eq (by ring)
  exact ⟨hrt.differentiableAt, hrs, hrg, hrP, hrB⟩

/-- A shifted Calabi support yields both relative cutoff bounds with separate derivatives. -/
theorem exists_relative_distance_cutoff_lower_support
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t R K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (S.base.metric t) O x).toReal)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφanti : Antitone φ)
    (hφ0 : ∀ s, 0 ≤ φ s) {C : ℝ} (hC : 0 ≤ C)
    (hφgrad : ∀ s, (deriv φ s) ^ 2 ≤ C * φ s)
    (hφlap : ∀ s, -C * φ s ≤ deriv (deriv φ) s)
    {σ : ℝ → ℝ} (hσ : DifferentiableAt ℝ σ t)
    (hshift : 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
      K * R ≤ deriv σ t) {b : ℝ} (hb : 0 < b) :
    let h : ℝ → M → ℝ := fun s y =>
      φ (((riemannianEDistOf (S.base.metric s) O y).toReal + σ s) / b)
    ∃ q : ℝ → M → ℝ,
      q t x = h t x ∧
      (∀ᶠ p : ℝ × M in 𝓝 (t, x), 0 ≤ q p.1 p.2 ∧ q p.1 p.2 ≤ h p.1 p.2) ∧
      DifferentiableAt ℝ (fun s => q s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
      MDiffAt (T% fun y => gradientFun (S.base.metric t) (q t) y) x ∧
      (deriv (fun s => q s x) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (q t) x ≤
        (C / b ^ 2) * h t x) ∧
      (S.base.metric t).inner x (gradientFun (S.base.metric t) (q t) x)
        (gradientFun (S.base.metric t) (q t) x) ≤ (C / b ^ 2) * h t x := by
  obtain ⟨ρ, hρe, hρu, hρt, hρs, hρg, hρsq, hρP⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball S hS ht hcomplete O hR hK hRic x hx
  let g := S.base.metric t
  let d : ℝ → M → ℝ := fun s y =>
    ((riemannianEDistOf (S.base.metric s) O y).toReal + σ s) / b
  let r : ℝ → M → ℝ := fun s y => (ρ s y + σ s) / b
  have hre : r t x = d t x := by dsimp only [r, d]; rw [hρe]
  have hOx : O ≠ x := by
    intro he
    rw [← he, riemannianEDistOf_self, ENNReal.toReal_zero] at hx
    linarith only [hx, hR]
  have hru : ∀ᶠ p : ℝ × M in 𝓝 (t, x), d p.1 p.2 ≤ r p.1 p.2 := by
    have hne : ∀ᶠ y in 𝓝 x, y ≠ O := eventually_ne_nhds hOx.symm
    filter_upwards [continuousAt_snd.eventually hρu, continuousAt_snd.eventually hne]
      with p hp hpy
    have he := hp p.1
    have hρpos : 0 < ρ p.1 p.2 := ENNReal.ofReal_pos.mp
      ((distance_pos_of_ne (S.base.metric p.1) hpy.symm).trans_le he)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal hρpos.le] at hr
    exact div_le_div_of_nonneg_right (add_le_add hr le_rfl) hb.le
  obtain ⟨hrt, hrs, hrg, hrP, hrB⟩ := shifted_support_data g
    (ρ := ρ) (σ := σ) (t := t) (x := x) (b := b)
    hρt hρs hρg hρsq hρP hσ hshift hb
  have result := _root_.RicciFlow.Analysis.Parabolic.relative_profile_lower_support g
    (d := d) (r := r) (t := t) (x := x) (φ := φ) (C := C) (B := (1 / b) ^ 2)
    hφ hφanti hφ0 hC hφgrad hφlap hre hru hrt hrs hrg hrP hrB
  refine ⟨fun s y => φ (r s y), ?_⟩
  have hcoef : C * (1 / b) ^ 2 = C / b ^ 2 := by ring
  simpa only [hcoef] using result

/-- Cover the inner constant region and the entire outer region by actual lower supports.
At argument one the Calabi branch applies, including its closed radius condition. -/
theorem exists_global_distance_profile_lower_support
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t R K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (x : M) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφanti : Antitone φ)
    (hφ0 : ∀ s, 0 ≤ φ s) (hφone : ∀ s, s ≤ 1 → φ s = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hφgrad : ∀ s, (deriv φ s) ^ 2 ≤ C * φ s)
    (hφlap : ∀ s, -C * φ s ≤ deriv (deriv φ) s)
    {σ : ℝ → ℝ} (hσ : DifferentiableAt ℝ σ t)
    (hshift : 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
      K * R ≤ deriv σ t) {b : ℝ} (hb : 0 < b)
    (harg : ContinuousAt (fun p : ℝ × M =>
      ((riemannianEDistOf (S.base.metric p.1) O p.2).toReal + σ p.1) / b) (t, x))
    (hradius : 1 ≤ ((riemannianEDistOf (S.base.metric t) O x).toReal + σ t) / b →
      R ≤ (riemannianEDistOf (S.base.metric t) O x).toReal) :
    let h : ℝ → M → ℝ := fun s y =>
      φ (((riemannianEDistOf (S.base.metric s) O y).toReal + σ s) / b)
    ∃ q : ℝ → M → ℝ,
      q t x = h t x ∧
      (∀ᶠ p : ℝ × M in 𝓝 (t, x), 0 ≤ q p.1 p.2 ∧ q p.1 p.2 ≤ h p.1 p.2) ∧
      DifferentiableAt ℝ (fun s => q s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y) ∧
      MDiffAt (T% fun y => gradientFun (S.base.metric t) (q t) y) x ∧
      (deriv (fun s => q s x) t -
        laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (q t) x ≤
        (C / b ^ 2) * h t x) ∧
      (S.base.metric t).inner x (gradientFun (S.base.metric t) (q t) x)
        (gradientFun (S.base.metric t) (q t) x) ≤ (C / b ^ 2) * h t x := by
  dsimp only
  by_cases hc : 1 ≤ ((riemannianEDistOf (S.base.metric t) O x).toReal + σ t) / b
  · exact exists_relative_distance_cutoff_lower_support S hS ht hcomplete O hR hK hRic x
      (hradius hc) hφ hφanti hφ0 hC hφgrad hφlap hσ hshift hb
  · have hc' := lt_of_not_ge hc
    have he := hφone _ hc'.le
    have hevent : ∀ᶠ p : ℝ × M in 𝓝 (t, x),
        φ (((riemannianEDistOf (S.base.metric p.1) O p.2).toReal + σ p.1) / b) = 1 := by
      filter_upwards [harg.eventually (gt_mem_nhds hc')] with p hp
      exact hφone _ hp.le
    have hg : MDiffAt (T% fun y => gradientFun (S.base.metric t) (fun _ : M => (1:ℝ)) y) x :=
      (gradientFun_contMDiffAt_one (S.base.metric t)
        (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun _ : M => (1:ℝ)) x)).mdifferentiableAt
          (by norm_num)
    refine ⟨fun _ _ => 1, he.symm, ?_, differentiableAt_const _,
      Filter.Eventually.of_forall (fun _ => mdifferentiableAt_const), hg, ?_, ?_⟩
    · filter_upwards [hevent] with p hp
      simp only [hp, le_refl, and_true]
      norm_num
    · rw [deriv_const, laplacian_const, he]
      simpa using div_nonneg hC (sq_nonneg b)
    · rw [gradientFun_const, he]
      simpa using div_nonneg hC (sq_nonneg b)


end RicciFlow.Geometry.Flow
