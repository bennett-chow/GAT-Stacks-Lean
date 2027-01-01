/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelTrace
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Interior agreement and the Dirichlet graph norm -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The physical square error density for scalar Dirichlet approximation. -/
def nativeGraphSquare (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (v : M → ℝ) (x : M) : ℝ :=
  v x ^ 2 + normGradSqFun g v x + laplacian (LeviCivita g) g v x ^ 2

/-- Smooth trials can agree with u below any prescribed smaller level.
Only their values must vanish at the boundary. -/
def nativeSublevelGraphCore (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (u : M → ℝ) : Prop :=
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  ∀ r : ℝ, r < l → ∀ ε : ℝ, 0 < ε →
    ∃ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, ρ x = l → v x = 0) ∧
      (∀ x, ρ x < r → v x = u x) ∧
      Integrable (nativeGraphSquare g (fun x => v x - u x)) μ ∧
      (∫ x, nativeGraphSquare g (fun y => v y - u y) x ∂μ) ≤ ε

/-- Pass to one sequence without a boundary second derivative of the limit. -/
def nativeSublevelGraphContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    ∀ u : M → ℝ, nativeSublevelTrace g ρ l u → nativeSublevelGraphCore g ρ l u →
      nativeDirichletApproximation g ρ l u

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open private signed_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit

omit [SigmaCompactSpace M] [T2Space M] in
private lemma graph_comparison (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u v : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x)
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ v x) :
    nativeGraphSquare g v x ≤
      2 * (nativeGraphSquare g (fun y => v y - u y) x + nativeGraphSquare g u x) := by
  have hg : gradFun g (fun y => v y - u y) x = gradFun g v x - gradFun g u x :=
    gradientFun_sub g (hv.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  have h₁ (a b : ℝ) : a ^ 2 ≤ 2 * ((a - b) ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (a - 2 * b)]
  have h₂ (a b : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x a a ≤ 2 * (g.inner x (a - b) (a - b) + g.inner x b b) := by
    have h := metric_inner_self_nonneg g x (a - b - b)
    simp only [map_sub, sub_apply] at h ⊢
    linarith only [h]
  unfold nativeGraphSquare
  rw [laplacian_sub_at_of_contMDiffAt _ _ hv hu]
  simp only [normGradSqFun_def, hg]
  linarith only [h₁ (v x) (u x), h₂ (gradFun g v x) (gradFun g u x),
    h₁ (laplacian (LeviCivita g) g v x) (laplacian (LeviCivita g) g u x)]

private lemma in_open_sublevel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hr : RegularLevel (E := E) ρ l) :
    ∀ᵐ x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l), ρ x < l := by
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  have hn : ∀ᵐ x ∂m, ρ x ≠ l := by
    simpa only [ae_iff, not_not] using (native_sublevel_volume g ρ l hr).1
  have hm : MeasurableSet (domain ρ l) :=
    (isClosed_le ρ.contMDiff.continuous continuous_const).measurableSet
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hn] with x hx hx'
  exact lt_of_le_of_ne hx hx'

omit [SigmaCompactSpace M] [T2Space M] in
private lemma graph_agree (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u v : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x)
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ v x) (h : v =ᶠ[𝓝 x] u) :
    gradFun g v x = gradFun g u x ∧
      laplacian (LeviCivita g) g v x = laplacian (LeviCivita g) g u x ∧
      nativeGraphSquare g (fun y => v y - u y) x = 0 := by
  have hg : gradFun g v x = gradFun g u x := by
    simp only [gradFun_def, h.mfderiv_eq]
    rfl
  have hl := laplacian_congr_of_eventuallyEq (LeviCivita g) g hv hu h
  have hd : gradFun g (fun y => v y - u y) x = gradFun g v x - gradFun g u x :=
    gradientFun_sub g (hv.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  refine ⟨hg, hl, ?_⟩
  unfold nativeGraphSquare
  dsimp only
  rw [laplacian_sub_at_of_contMDiffAt _ _ hv hu, normGradSqFun_def, hd, h.self_of_nhds, hg, hl]
  simp

private lemma graph_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F R : ℕ → X → ℝ} {u H : X → ℝ}
    (hi : ∀ n, Integrable (R n) μ) (hh : Integrable H μ)
    (ht : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0))
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, R n x = 0 ∧ F n x = u x)
    (hf : ∀ n, Integrable (F n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ 2 * (R n x + H x)) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  have hm : Tendsto (fun n => ∫ x, 2 * (R n x + H x) ∂μ)
      atTop (𝓝 (∫ x, 2 * H x ∂μ)) := by
    simp only [integral_const_mul, integral_add (hi _) hh]
    simpa only [zero_add] using (ht.add_const (∫ x, H x ∂μ)).const_mul 2
  have hp : ∀ᵐ x ∂μ, Tendsto (fun n => 2 * (R n x + H x)) atTop (𝓝 (2 * H x)) := by
    filter_upwards [he] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    simp only [hn.1, zero_add]
  exact (signed_limit (fun n => ((hi n).add hh).const_mul 2) (hh.const_mul 2)
    hp hm hf (he.mono fun _ h =>
      tendsto_const_nhds.congr' (h.mono fun _ hn => hn.2.symm)) hb).2

private lemma two_energies (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hc : IsCompact (domain ρ l))
    (u : M → ℝ) (v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
    let R := fun n => nativeGraphSquare g (fun y => v n y - u y)
    let T := fun (f : M → ℝ) x => f x ^ 2 + normGradSqFun g f x
    let D := fun x => laplacian (LeviCivita g) g u x ^ 2
    Integrable (nativeGraphSquare g u) μ → (∀ n, Integrable (R n) μ) →
    Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0) →
    (∀ᵐ x ∂μ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x ∧
      ∀ᶠ n in atTop, (v n : M → ℝ) =ᶠ[𝓝 x] u) →
    Tendsto (fun j => ∫ x, T (v j) x ∂μ) atTop (𝓝 (∫ x, T u x ∂μ)) ∧
    Tendsto (fun j => ∫ x, (ΔG g (v j) x) ^ 2 ∂μ) atTop (𝓝 (∫ x, D x ∂μ)) := by
  intro μ R T D hi hr ht he
  let m := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts m := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hn (j : ℕ) (x : M) : 0 ≤ T (v j) x :=
    add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _)
  have hδ (j : ℕ) (x : M) : laplacian (LeviCivita g) g (v j) x = ΔG g (v j) x :=
    laplacian_levi_eq g (v j).contMDiff x
  constructor
  · apply graph_limit hr hi ht
    · filter_upwards [he] with x hx
      filter_upwards [hx.2] with n hn
      obtain ⟨hg, _, hz⟩ := graph_agree g hx.1 ((v n).contMDiff x) hn
      refine ⟨hz, ?_⟩
      simp only [T, hn.self_of_nhds, normGradSqFun_def, hg]
    · exact fun n => (((v n).contMDiff.continuous.pow 2).add
        (normGradSqFun_continuous g (v n).contMDiff)).continuousOn.integrableOn_compact
          (μ := m) hc
    intro n
    filter_upwards [he] with x hx
    rw [abs_of_nonneg (hn n x)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (graph_comparison g hx.1 ((v n).contMDiff x))
  apply graph_limit hr hi ht
  · filter_upwards [he] with x hx
    filter_upwards [hx.2] with n hn
    obtain ⟨_, hl, hz⟩ := graph_agree g hx.1 ((v n).contMDiff x) hn
    exact ⟨hz, congrArg (· ^ 2) ((hδ n x).symm.trans hl)⟩
  · exact fun n => ((Δ_g_contMDiff g (v n)).continuous.pow 2).continuousOn.integrableOn_compact
      (μ := m) hc
  intro n
  filter_upwards [he] with x hx
  rw [abs_of_nonneg (sq_nonneg _), ← hδ]
  exact (le_add_of_nonneg_left (hn n x)).trans (graph_comparison g hx.1 ((v n).contMDiff x))

/-- The trials recover all interior jets on the same sequence used for both energies. -/
theorem native_sublevel_graph (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelGraphContract g := by
  intro ρ l hc hr u hu hcore
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  let ε := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hz hv hi hm using fun n =>
    hcore (l - ε n) (sub_lt_self l (hε n)) (ε n) (hε n)
  let R := fun n => nativeGraphSquare g (fun y => v n y - u y)
  have ht : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε' ?_ hm
    intro n
    exact integral_nonneg fun x => add_nonneg
      (add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _)) (sq_nonneg _)
  have he : ∀ᵐ x ∂μ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x ∧
      ∀ᶠ n in atTop, (v n : M → ℝ) =ᶠ[𝓝 x] u := by
    filter_upwards [in_open_sublevel g ρ l hr] with x hx
    refine ⟨hu.1 x hx, ?_⟩
    filter_upwards [hε'.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hn
    have hh : ρ x < l - ε n := lt_sub_comm.mp hn
    filter_upwards [ρ.contMDiff.continuous.continuousAt.eventually
      (gt_mem_nhds hh)] with y hy
    exact hv n y hy
  obtain ⟨hT, hD⟩ := two_energies g ρ l hc u v (hu.2.2.1.add hu.2.2.2.1) hi ht he
  refine ⟨hu.2.2.1, hu.2.2.2.1, v, hz, hT, ?_, ?_, hD⟩
  · filter_upwards [he] with x hx
    exact ⟨tendsto_const_nhds.congr' (hx.2.mono fun _ h => h.self_of_nhds.symm),
      tendsto_const_nhds.congr' (hx.2.mono fun n h =>
        (graph_agree g hx.1 ((v n).contMDiff x) h).1.symm)⟩
  filter_upwards [he] with x hx
  intro Y Z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.2] with n hn
  exact congrArg (fun A => A Y Z) (hessFun_congr g hn).symm

end DifferentialGeometry.PDE.RicciFlow
end
