/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceChartChildren
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear

/-! # The radial integrands in a chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). We prove the integrand child
`RadialChartIntegrandStatement` of `ConeLimitRadialChartConvergence.lean`.

On late rows `Ψ = chart ∘ c.symm` is a smooth immersion near `K'`. In the chart the three
radial integrands are continuous functions of the coordinate data
`(G, ∂G, q, ∂q, ∂²q, ∂y)`, where `G` is the pulled back metric matrix, `q` the almost radial
potential and `y` the splitting coordinates:

* the Hessian defect `|∇²q - 2(g - Σ dyₐ ⊗ dyₐ)|²` is `radJetNormSq` of the coordinate
  `2`-jet of `q` and the first derivatives of the `yₐ` (`radialChartHessianFormula`, from the
  coordinate Hessian `hessFun_basis_eq_jetHess` and `normSq0S_two_eq_coord`);
* the energy and pairing defects are dual Gram entries `gramOfForm G ∂q ∂q` and
  `gramOfForm G ∂q ∂yₐ` (`chartGradInner`, from `gram_eq_gramOfForm`).

The same formulas hold on the limit through `c.symm` (after replacing the limit potential by
a global smooth germ). The row potentials `q_i = 4τ_i(f_i - W_i) - Σ yᵢ²` converge to
`q∞ = 4(τ∞ - σ)(f∞ - W∞) - Σ y∞²` in `C²` on `[σ₀, σ₁] × K'` (`radialPotential_conv`: the
window convergence of the potentials and coordinates, of the ages and of the entropies), so
the chart data converge uniformly there, the limit data are continuous, and the formulas
are continuous at an invertible metric matrix; compactness finishes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure.RadialChartDensity RicciFlow.Bamler.Structure.RowSliceChart
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
namespace RadialChartIntegrand

/-! ## The radial coordinate defect -/

section Jet

variable {d k : ℕ}

/-- The coordinate radial tensor `H_ab - 2(G_ab - Σ_c ∂_a Y_c ∂_b Y_c)`. -/
def radJetT (D : CoordJet d) (dY : Fin k → Fin d → ℝ) (a b : Fin d) : ℝ :=
  jetHess D a b - 2 * (D.1 a b - ∑ c, dY c a * dY c b)

/-- Its squared norm `G^{aa'} G^{bb'} T_ab T_a'b'`. -/
def radJetNormSq (D : CoordJet d) (dY : Fin k → Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ a', ∑ b', D.1⁻¹ a a' * D.1⁻¹ b b' * radJetT D dY a b * radJetT D dY a' b'

theorem tendsto_radJetNormSq {α : Type*} {l : Filter α} {D : α → CoordJet d} {D₀ : CoordJet d}
    {dY : α → Fin k → Fin d → ℝ} {dY₀ : Fin k → Fin d → ℝ} (hD : Tendsto D l (𝓝 D₀))
    (hY : Tendsto dY l (𝓝 dY₀)) (h0 : D₀.1.det ≠ 0) :
    Tendsto (fun x => radJetNormSq (D x) (dY x)) l (𝓝 (radJetNormSq D₀ dY₀)) := by
  have hi := tendsto_jet_inv hD h0
  have hY' (c : Fin k) (a : Fin d) : Tendsto (fun x => dY x c a) l (𝓝 (dY₀ c a)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY c) a
  have hT (a b : Fin d) : Tendsto (fun x => radJetT (D x) (dY x) a b) l
      (𝓝 (radJetT D₀ dY₀ a b)) :=
    (tendsto_jetHess hD h0 a b).sub (tendsto_const_nhds.mul
      ((tendsto_matrix_entry hD.fst_nhds a b).sub
        (tendsto_finsetSum _ fun c _ => (hY' c a).mul (hY' c b))))
  unfold radJetNormSq
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun a' _ => tendsto_finsetSum _ fun b' _ => ?_
  exact (((tendsto_matrix_entry hi a a').mul (tendsto_matrix_entry hi b b')).mul
    (hT a b)).mul (hT a' b')

end Jet

/-! ## The chart formulas -/

/-- A positive bilinear form is injective. -/
theorem injective_of_pos' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : V →L[ℝ] V →L[ℝ] ℝ} (hpos : ∀ v : V, v ≠ 0 → 0 < β v v) : Function.Injective β := by
  intro u₁ u₂ h12
  by_contra hne
  have h := hpos _ (sub_ne_zero.mpr hne)
  have h0 : β (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
  rw [h0] at h
  simp at h

section Formula

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Evaluation of the radial tensor `∇²q - 2(g - Σ dYₐ ⊗ dYₐ)` on a pair of vectors. -/
theorem radialTensor_apply (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ} (q : M → ℝ)
    (Y : Fin k → M → ℝ) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (hessTensorAt h q x - (2 : ℝ) • (metricTensor0S h x - ∑ a : Fin k,
      (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) x).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) x)))
      (fun c : Fin 2 => if c = 0 then u else v) =
    hessFun h q x u v - 2 * (h.inner x u v - ∑ a : Fin k,
      mvfderiv (I := 𝓘(ℝ, E)) (Y a) x u * mvfderiv (I := 𝓘(ℝ, E)) (Y a) x v) := by
  have hp (a : Fin k) : (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) x).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) x) (fun c : Fin 2 => if c = 0 then u else v) =
      mvfderiv (I := 𝓘(ℝ, E)) (Y a) x u * mvfderiv (I := 𝓘(ℝ, E)) (Y a) x v := by
    have hpt (w : Fin 1 → TangentSpace 𝓘(ℝ, E) x) :
        differential1FormFun (I := 𝓘(ℝ, E)) (Y a) x w =
          mvfderiv (I := 𝓘(ℝ, E)) (Y a) x (w 0) := by
      have e : w = fun _ => w 0 := funext fun c => by fin_cases c; rfl
      rw [e]
      exact dualToCotangent_apply _ _
    rw [Tensor0SSpace.product_apply, hpt, hpt]
    simp
  simp only [sub_apply, smul_apply, sum_apply, metricTensor0S_apply, smul_eq_mul, hp]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The chain rule for a real function read through `Ψ`. -/
theorem fderiv_comp_chart {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → M}
    {w : EuclideanSpace ℝ (Fin d)} (hΨ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Ψ w) {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Ψ w)) :
    fderiv ℝ (fun v => f (Ψ v)) w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Ψ w) : E →L[ℝ] ℝ).comp
        (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
  fderiv_eq_of_hasFDerivAt_euclid (hasMFDerivAt_iff_hasFDerivAt.mp
    (hf.hasMFDerivAt.comp w hΨ.hasMFDerivAt))

/-- **The radial Hessian defect through a local diffeomorphism.** With `d = dim M` and an
invertible pulled back metric matrix at `w`, the squared norm of
`∇²q - 2(g - Σ dYₐ ⊗ dYₐ)` at `Ψ w` is `radJetNormSq` of the coordinate `2`-jet of `q ∘ Ψ`
and the first derivatives of the `Yₐ ∘ Ψ`. -/
theorem radialChartHessianFormula [NeZero (Module.finrank ℝ E)]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d k : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → M}
    {q : M → ℝ} {Y : Fin k → M → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hd : d = Module.finrank ℝ E) (hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w)
    (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q)
    (hY : ∀ a, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y a) (Ψ w))
    (hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun v => q (Ψ v)) w).1.det ≠ 0) :
    normSq0S h (Ψ w) 2 (hessTensorAt h q (Ψ w) - (2 : ℝ) • (metricTensor0S h (Ψ w) -
      ∑ a : Fin k, (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) (Ψ w)).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) (Ψ w)))) =
      radJetNormSq (coordJet (pullbackMetricCoefficients h Ψ) (fun v => q (Ψ v)) w)
        (fun a l => fderiv ℝ (fun v => Y a (Ψ v)) w (basisVec l)) := by
  set D := coordJet (pullbackMetricCoefficients h Ψ) (fun v => q (Ψ v)) w with hD
  obtain ⟨b, hb⟩ := ChartFormula.exists_basis_of_det (E := E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (h.inner (Ψ w) : E →L[ℝ] E →L[ℝ] ℝ) hd hdet
  have hinv := ChartFormula.metricInverseInBasis_coordJet h hdet b hb
  have hΨd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Ψ w := hΨ.mdifferentiableAt (by simp)
  have hdY (a : Fin k) (i : Fin d) : mvfderiv (I := 𝓘(ℝ, E)) (Y a) (Ψ w) (b i) =
      fderiv ℝ (fun v => Y a (Ψ v)) w (basisVec i) := by
    rw [fderiv_comp_chart hΨd (hY a), hb]
    rfl
  have hG (i j : Fin d) : h.inner (Ψ w) (b i) (b j) = D.1 i j := by
    rw [hb, hb]
    rfl
  have key (i j : Fin d) : (hessTensorAt h q (Ψ w) - (2 : ℝ) • (metricTensor0S h (Ψ w) -
      ∑ a : Fin k, (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) (Ψ w)).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (Y a) (Ψ w))))
        (fun c : Fin 2 => if c = 0 then b i else b j) =
      radJetT D (fun a l => fderiv ℝ (fun v => Y a (Ψ v)) w (basisVec l)) i j := by
    refine (radialTensor_apply h q Y (Ψ w) (b i) (b j)).trans ?_
    rw [ChartFormula.hessFun_basis_eq_jetHess h hΨ hq hdet b hb i j, hG]
    simp only [hdY]
    rfl
  rw [normSq0S_two_eq_coord h (Ψ w) b _ hinv]
  unfold radJetNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l _ => ?_
  exact congrArg₂ (fun x y => D.1⁻¹ i k' * D.1⁻¹ j l * x * y) (key i j) (key k' l)

/-- **Gradient pairings through a local diffeomorphism.** With `d = dim M` and a positive
pulled back metric at `w`, the pairing of two gradients at `Ψ w` is the dual Gram entry of
the chart derivatives for the pulled back metric. -/
theorem chartGradInner (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → M} {w : EuclideanSpace ℝ (Fin d)}
    (hd : d = Module.finrank ℝ E) (hΨ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Ψ w) {f₁ f₂ : M → ℝ}
    (h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₁ (Ψ w))
    (h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₂ (Ψ w))
    (hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < pullbackMetricCoefficients h Ψ w v v) :
    h.inner (Ψ w) (gradFun h f₁ (Ψ w)) (gradFun h f₂ (Ψ w)) =
      gramOfForm (pullbackMetricCoefficients h Ψ w) (fderiv ℝ (fun v => f₁ (Ψ v)) w)
        (fderiv ℝ (fun v => f₂ (Ψ v)) w) := by
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hR : pullbackMetricCoefficients h Ψ w ∈
      range ((↑) : (EuclideanSpace ℝ (Fin d) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    exists_equiv_of_injective _ (injective_of_pos' hpos)
  rw [fderiv_comp_chart hΨ h1, fderiv_comp_chart hΨ h2]
  exact gram_eq_gramOfForm hfr (h.inner (Ψ w) : E →L[ℝ] E →L[ℝ] ℝ)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (la := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₁ (Ψ w) : E →L[ℝ] ℝ))
    (lb := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f₂ (Ψ w) : E →L[ℝ] ℝ))
    (fun v => inner_gradFun _ _ _ v) (fun v => inner_gradFun _ _ _ v) hR

end Formula

/-! ## `C^p` convergence of algebraic combinations -/

section Conv

variable {P' G' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup G']
  [NormedSpace ℝ G']

theorem norm_iteratedFDeriv_const_le (r : ℕ) (c : G') (x : P') :
    ‖iteratedFDeriv ℝ r (fun _ : P' => c) x‖ ≤ ‖c‖ := by
  cases r with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ r =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
    simp

/-- Constant functions with converging values converge in every `C^p`. -/
theorem mapCP_const_tendsto {K : Set P'} {p : ℕ} {c : ℕ → G'} {c₀ : G'}
    (hc : Tendsto c atTop (𝓝 c₀)) :
    MapCPConvergenceOn K p (fun i (_ : P') => c i) (fun _ => c₀) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hc.eventually (Metric.closedBall_mem_nhds c₀ hε))
  refine ⟨k0, fun k hk r _ x _ => ?_⟩
  unfold mapDerivNorm
  refine (norm_iteratedFDeriv_const_le r (c k - c₀) x).trans ?_
  rw [← dist_eq_norm]
  exact hk0 k hk

/-- Sums of `C^p`-convergent sequences, with the rows eventually `C^p` on `K`. -/
theorem mapCP_add {K : Set P'} {p : ℕ} {u v : ℕ → P' → G'} {u₀ v₀ : P' → G'}
    (hu : MapCPConvergenceOn K p u u₀) (hv : MapCPConvergenceOn K p v v₀)
    (huc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (u i) x)
    (hu₀ : ∀ x ∈ K, ContDiffAt ℝ p u₀ x)
    (hvc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (v i) x)
    (hv₀ : ∀ x ∈ K, ContDiffAt ℝ p v₀ x) :
    MapCPConvergenceOn K p (fun i x => u i x + v i x) (fun x => u₀ x + v₀ x) := by
  intro ε hε
  obtain ⟨k1, hk1⟩ := hu (ε / 2) (by positivity)
  obtain ⟨k2, hk2⟩ := hv (ε / 2) (by positivity)
  obtain ⟨k3, hk3⟩ := eventually_atTop.mp (huc.and hvc)
  refine ⟨max (max k1 k2) k3, fun k hk r hr x hx => ?_⟩
  have h1 : k1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have h2 : k2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have h3 : k3 ≤ k := (le_max_right _ _).trans hk
  have hcu : ContDiffAt ℝ r (fun y => u k y - u₀ y) x :=
    (((hk3 k h3).1 x hx).sub (hu₀ x hx)).of_le (by exact_mod_cast hr)
  have hcv : ContDiffAt ℝ r (fun y => v k y - v₀ y) x :=
    (((hk3 k h3).2 x hx).sub (hv₀ x hx)).of_le (by exact_mod_cast hr)
  have heq : (fun y => u k y + v k y - (u₀ y + v₀ y)) =
      (fun y => u k y - u₀ y) + fun y => v k y - v₀ y := by
    funext y
    simp only [Pi.add_apply]
    abel
  unfold mapDerivNorm
  rw [heq, iteratedFDeriv_add_apply hcu hcv]
  calc _ ≤ mapDerivNorm r (u k) u₀ x + mapDerivNorm r (v k) v₀ x := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk1 k h1 r hr x hx) (hk2 k h2 r hr x hx)
    _ = ε := by ring

/-- Differences of `C^p`-convergent sequences, with the rows eventually `C^p` on `K`. -/
theorem mapCP_sub {K : Set P'} {p : ℕ} {u v : ℕ → P' → G'} {u₀ v₀ : P' → G'}
    (hu : MapCPConvergenceOn K p u u₀) (hv : MapCPConvergenceOn K p v v₀)
    (huc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (u i) x)
    (hu₀ : ∀ x ∈ K, ContDiffAt ℝ p u₀ x)
    (hvc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (v i) x)
    (hv₀ : ∀ x ∈ K, ContDiffAt ℝ p v₀ x) :
    MapCPConvergenceOn K p (fun i x => u i x - v i x) (fun x => u₀ x - v₀ x) := by
  intro ε hε
  obtain ⟨k1, hk1⟩ := hu (ε / 2) (by positivity)
  obtain ⟨k2, hk2⟩ := hv (ε / 2) (by positivity)
  obtain ⟨k3, hk3⟩ := eventually_atTop.mp (huc.and hvc)
  refine ⟨max (max k1 k2) k3, fun k hk r hr x hx => ?_⟩
  have h1 : k1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have h2 : k2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have h3 : k3 ≤ k := (le_max_right _ _).trans hk
  have hcu : ContDiffAt ℝ r (fun y => u k y - u₀ y) x :=
    (((hk3 k h3).1 x hx).sub (hu₀ x hx)).of_le (by exact_mod_cast hr)
  have hcv : ContDiffAt ℝ r (fun y => v k y - v₀ y) x :=
    (((hk3 k h3).2 x hx).sub (hv₀ x hx)).of_le (by exact_mod_cast hr)
  have heq : (fun y => u k y - v k y - (u₀ y - v₀ y)) =
      (fun y => u k y - u₀ y) - fun y => v k y - v₀ y := by
    funext y
    simp only [Pi.sub_apply]
    abel
  unfold mapDerivNorm
  rw [heq, iteratedFDeriv_sub_apply hcu hcv]
  calc _ ≤ mapDerivNorm r (u k) u₀ x + mapDerivNorm r (v k) v₀ x := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk1 k h1 r hr x hx) (hk2 k h2 r hr x hx)
    _ = ε := by ring

/-- Finite sums of `C^p`-convergent sequences, with the rows eventually `C^p` on `K`. -/
theorem mapCP_sum {ι : Type*} (s : Finset ι) {K : Set P'} {p : ℕ} {u : ι → ℕ → P' → G'}
    {u₀ : ι → P' → G'} (h : ∀ a ∈ s, MapCPConvergenceOn K p (u a) (u₀ a))
    (hc : ∀ᶠ i in atTop, ∀ a ∈ s, ∀ x ∈ K, ContDiffAt ℝ p (u a i) x)
    (h₀ : ∀ a ∈ s, ∀ x ∈ K, ContDiffAt ℝ p (u₀ a) x) :
    MapCPConvergenceOn K p (fun i x => ∑ a ∈ s, u a i x) (fun x => ∑ a ∈ s, u₀ a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        mapCP_const_tendsto (K := K) (p := p) (c := fun _ => (0 : G')) tendsto_const_nhds
  | insert a t hat ih =>
      have ha : a ∈ insert a t := Finset.mem_insert_self a t
      have hsub : ∀ b ∈ t, b ∈ insert a t := fun b hb => Finset.mem_insert_of_mem hb
      have ih' := ih (fun b hb => h b (hsub b hb))
        (hc.mono fun i hi b hb => hi b (hsub b hb)) (fun b hb => h₀ b (hsub b hb))
      simp only [Finset.sum_insert hat]
      exact mapCP_add (h a ha) ih' (hc.mono fun i hi x hx => hi a ha x hx) (h₀ a ha)
        (hc.mono fun i hi x hx => ContDiffAt.sum fun b hb => hi b (hsub b hb) x hx)
        (fun x hx => ContDiffAt.sum fun b hb => h₀ b (hsub b hb) x hx)

end Conv

/-! ## Convergence of chart jets -/

section Jets

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The basis derivatives of uniformly converging slices converge along `atTop ×ˢ 𝓝[B] q₀`. -/
theorem tendsto_fderiv_basis {FR : ℕ → ℝ × E4 → ℝ} {FL : ℝ × E4 → ℝ} {B : Set (ℝ × E4)}
    {q₀ : ℝ × E4} (hq₀ : q₀ ∈ B)
    (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hC2 : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ (fun v => FL (p.1, v)) p.2) B) :
    Tendsto (fun p : ℕ × (ℝ × E4) => fun l : Fin 4 =>
        fderiv ℝ (fun v => FR p.1 (p.2.1, v)) p.2.2 (basisVec l)) (atTop ×ˢ 𝓝[B] q₀)
      (𝓝 fun l => fderiv ℝ (fun v => FL (q₀.1, v)) q₀.2 (basisVec l)) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  exact tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) => fderiv ℝ (fun v => FR i (p.1, v)) p.2 (basisVec l))
    (f := fun p => fderiv ℝ (fun v => FL (p.1, v)) p.2 (basisVec l))
    (fun ε hε => (hD1 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_le l)).trans (hi p hp)))
    ((hC2.clm_apply continuousOn_const) q₀ hq₀)

/-- **Convergence of the chart `2`-jets** along `atTop ×ˢ 𝓝[B] q₀`, from the uniform
convergence of the metric coefficients, their derivatives, and the first and second
derivatives of the slices, with continuous limits. -/
theorem tendsto_coordJet_of_uniform {Bi : ℕ → ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ}
    {Binf : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {FR : ℕ → ℝ × E4 → ℝ} {FL : ℝ × E4 → ℝ}
    {B : Set (ℝ × E4)} {q₀ : ℝ × E4} (hq₀ : q₀ ∈ B)
    (hG0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, ‖Bi i p.1 p.2 - Binf p.2‖ ≤ ε)
    (hG1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, ∀ l u v : E4, ‖l‖ ≤ 1 → ‖u‖ ≤ 1 →
      ‖v‖ ≤ 1 → |fderiv ℝ (Bi i p.1) p.2 l u v - fderiv ℝ Binf p.2 l u v| ≤ ε)
    (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hD2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ 2 (fun v => FR i (p.1, v)) p.2 -
        iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hC0 : ContinuousOn (fun p : ℝ × E4 => Binf p.2) B)
    (hC1 : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ Binf p.2) B)
    (hC2 : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ (fun v => FL (p.1, v)) p.2) B)
    (hC4 : ∀ a b : Fin 4, ContinuousOn (fun p : ℝ × E4 =>
      iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2 ![basisVec a, basisVec b]) B) :
    Tendsto (fun p : ℕ × (ℝ × E4) =>
        coordJet (Bi p.1 p.2.1) (fun v => FR p.1 (p.2.1, v)) p.2.2) (atTop ×ˢ 𝓝[B] q₀)
        (𝓝 (coordJet Binf (fun v => FL (q₀.1, v)) q₀.2)) ∧
      ContinuousWithinAt (fun p : ℝ × E4 => coordJet Binf (fun v => FL (p.1, v)) p.2) B q₀ := by
  have T1 (a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) => Bi i p.1 p.2 (basisVec a') (basisVec b'))
    (f := fun p => Binf p.2 (basisVec a') (basisVec b')) (fun ε hε => (hG0 ε hε).mono
      fun i hi p hp => by
        rw [Real.dist_eq]
        exact (abs_bilin_sub_le _ _ (norm_basisVec_le a') (norm_basisVec_le b')).trans
          (hi p hp))
    ((((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀)
  have T2 (l a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) => fderiv ℝ (Bi i p.1) p.2 (basisVec l) (basisVec a')
      (basisVec b'))
    (f := fun p => fderiv ℝ Binf p.2 (basisVec l) (basisVec a') (basisVec b'))
    (fun ε hε => (hG1 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq]
        exact hi p hp _ _ _ (norm_basisVec_le l) (norm_basisVec_le a')
          (norm_basisVec_le b'))
    ((((hC1.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const) q₀ hq₀)
  have T4 (a' b' : Fin 4) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) =>
      iteratedFDeriv ℝ 2 (fun v => FR i (p.1, v)) p.2 ![basisVec a', basisVec b'])
    (f := fun p => iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2
      ![basisVec a', basisVec b'])
    (fun ε hε => (hD2 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hi p hp)
        rw [Fin.prod_univ_two]
        exact (mul_le_mul (norm_basisVec_le a') (norm_basisVec_le b') (norm_nonneg _)
          zero_le_one).trans (by norm_num))
    ((hC4 a' b') q₀ hq₀)
  refine ⟨?_, ?_⟩
  · unfold coordJet
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T1 p q
    · exact tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2
        fun q => T2 l p q
    · exact tendsto_fderiv_basis hq₀ hD1 hC2
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T4 p q
  · unfold coordJet
    refine ContinuousWithinAt.prodMk ?_
      (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
    · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
        (((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀
    · exact continuousWithinAt_pi.2 fun l => continuousWithinAt_pi.2 fun p =>
        continuousWithinAt_pi.2 fun q => ((((hC1.clm_apply continuousOn_const).clm_apply
          continuousOn_const).clm_apply continuousOn_const) q₀ hq₀)
    · exact continuousWithinAt_pi.2 fun p => (hC2.clm_apply continuousOn_const) q₀ hq₀
    · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
        (hC4 p q) q₀ hq₀

end Jets

/-! ## The integrand child -/

section Integrand

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- A sequence constant in `i` converges in every `C^p` sense. -/
theorem mapCP_const_seq {K : Set (ℝ × E4)} {p : ℕ} (Φ : ℝ × E4 → ℝ) :
    MapCPConvergenceOn K p (fun _ => Φ) Φ := by
  intro ε hε
  exact ⟨0, fun _ _ _ _ _ _ => by simpa [mapDerivNorm, sub_self] using hε.le⟩

theorem mapCP_congr {K : Set (ℝ × E4)} {p : ℕ} {F F' : ℕ → ℝ × E4 → ℝ} {G G' : ℝ × E4 → ℝ}
    (hF : F = F') (hG : G = G') (h : MapCPConvergenceOn K p F G) :
    MapCPConvergenceOn K p F' G' :=
  hF ▸ hG ▸ h

/-- **The integrand child** (`RadialChartIntegrandStatement`). -/
theorem radialChartIntegrand {k : ℕ} : RadialChartIntegrandStatement.{u} E k := by
  intro hdim A X δ y hrows _ t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c η hη
  have hw := R.width_le
  have hwp := R.width_pos
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨Lc, hLc, hK'L, hLU⟩ := exists_compact_between hK'c R.nbhd_open hK'
  set W := interior Lc with hWdef
  have hWo : IsOpen W := isOpen_interior
  have hLt : Lc ⊆ c.target := hLU.trans R.nbhd_subset
  have hWL : W ⊆ Lc := interior_subset
  have hWt : W ⊆ c.target := hWL.trans hLt
  have hWU : W ⊆ R.nbhd := hWL.trans hLU
  set B : Set (ℝ × E4) := Icc σ₀ σ₁ ×ˢ K' with hBdef
  have hBc : IsCompact B := isCompact_Icc.prod hK'c
  set O : Set (ℝ × E4) := Ioo (-R.width) R.width ×ˢ W with hOdef
  have hOo : IsOpen O := isOpen_Ioo.prod hWo
  have hBO : B ⊆ O := prod_mono (Icc_subset_Ioo h0 h1) hK'L
  have hOU : O ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := prod_mono subset_rfl hWU
  have hBU : B ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := hBO.trans hOU
  have hBt : ∀ p ∈ B, p.2 ∈ c.target := fun p hp => hWt (hK'L hp.2)
  have hca {F : ℝ × E4 → ℝ} (hF : ContDiffOn ℝ ∞ F O) (p : ℝ × E4) (hp : p ∈ B) :
      ContDiffAt ℝ (2 : ℕ) F p :=
    (hF.contDiffAt (hOo.mem_nhds (hBO hp))).of_le (by simp)
  -- the late-row charts
  have hchart := R.strictMono.tendsto_atTop.eventually
    (L.eventually_chart_comp_symm (E := E) hc hLc hLt)
  have hΨ : ∀ᶠ i in atTop, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞
      (L.chart (R.subsequence i) ∘ c.symm) W ∧ ∀ z ∈ W, Function.Injective
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart (R.subsequence i) ∘ c.symm) z) := by
    filter_upwards [hchart] with i hi
    exact ⟨hi.2.2.2 W hWL hWo, fun z hz => hi.2.2.1 z (hWL hz)⟩
  -- times
  have hks (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      (X n).kernelStart ≤ t n + σ ∧ t n + σ < (X n).time := by
    obtain ⟨h1', -, -, h4, h5⟩ := hrows.time_bounds hage n
    constructor <;> linarith [hσ.1, hσ.2]
  have hφ (i : ℕ) (hi : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (L.chart (R.subsequence i) ∘ c.symm) W) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × E4 => (t (L.subsequence (R.subsequence i)) + p.1,
          (L.chart (R.subsequence i) ∘ c.symm) p.2)) O :=
    (contMDiff_const.add contMDiff_fst).contMDiffOn.prodMk
      (hi.comp contMDiff_snd.contMDiffOn fun p hp => hp.2)
  -- the row data in the chart
  set fR : Fin k → ℕ → ℝ × E4 → ℝ := fun a i p =>
    y (L.subsequence (R.subsequence i)) a (t (L.subsequence (R.subsequence i)) + p.1)
      (L.chart (R.subsequence i) (c.symm p.2)) with hfR
  set fL : Fin k → ℝ × E4 → ℝ := fun a p => R.coordinate a p.1 (c.symm p.2) with hfL
  set kR : ℕ → ℝ × E4 → ℝ := fun i p =>
    kernelPotential (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel (t (L.subsequence (R.subsequence i)) + p.1)
      (X (L.subsequence (R.subsequence i))).time
      (X (L.subsequence (R.subsequence i))).data.basepoint
      (L.chart (R.subsequence i) (c.symm p.2)) with hkR
  set kL : ℝ × E4 → ℝ := fun p => R.potential p.1 (c.symm p.2) with hkL
  set qR : ℕ → ℝ × E4 → ℝ := fun i p =>
    almostRadialPotential (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel (X (L.subsequence (R.subsequence i))).time 1
      (X (L.subsequence (R.subsequence i))).data.basepoint (y (L.subsequence (R.subsequence i)))
      (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
    with hqR
  set qL : ℝ × E4 → ℝ := fun p => R.radialPotential p.1 (c.symm p.2) with hqL
  have hfRs (a : Fin k) : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fR a i) O := by
    filter_upwards [hΨ] with i hi
    have hy := (hrows.coordinate_heat_window hage (L.subsequence (R.subsequence i)) a
      (η := 1 / 2) le_rfl).1
    have h := hy.comp (hφ i hi.1) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hkRs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (kR i) O := by
    filter_upwards [hΨ] with i hi
    have hk := kernelPotential_contMDiffOn_earlier
      (X (L.subsequence (R.subsequence i))).isKernel le_rfl
      (X (L.subsequence (R.subsequence i))).data.basepoint
    have h := hk.comp (hφ i hi.1) fun p hp =>
      ⟨⟨(hks _ p.1 hp.1).1, (hks _ p.1 hp.1).2⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hqRs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (qR i) O := by
    filter_upwards [hΨ] with i hi
    have hq := almostRadialPotential_contMDiffOn
      (X (L.subsequence (R.subsequence i))).isKernel le_rfl
      (U := Ioo (t (L.subsequence (R.subsequence i)) - R.width)
        (t (L.subsequence (R.subsequence i)) + R.width))
      (fun s hs => by
        have h := hks (L.subsequence (R.subsequence i)) (s - t (L.subsequence (R.subsequence i)))
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun a => (hrows.coordinate_heat_window hage (L.subsequence (R.subsequence i)) a
        (η := R.width) hw).1) 1 (X (L.subsequence (R.subsequence i))).data.basepoint
    have h := hq.comp (hφ i hi.1) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hfLs (a : Fin k) : ContDiffOn ℝ ∞ (fL a) O := (R.coordinate_smooth a).mono hOU
  have hkLs : ContDiffOn ℝ ∞ kL O := R.potential_smooth.mono hOU
  have hqLU : ContDiffOn ℝ ∞ qL (Ioo (-R.width) R.width ×ˢ R.nbhd) :=
    ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).mul
      (R.potential_smooth.sub contDiffOn_const)).sub
      (ContDiffOn.sum fun a _ => (R.coordinate_smooth a).pow 2)
  have hqLs : ContDiffOn ℝ ∞ qL O := hqLU.mono hOU
  -- `C²` convergence of the chart potentials
  have hn := R.strictMono.tendsto_atTop
  have hage4 : Tendsto (fun i => 4 * ((X (L.subsequence (R.subsequence i))).time -
      t (L.subsequence (R.subsequence i)))) atTop (𝓝 (4 * L.age)) :=
    (L.age_converges.comp hn).const_mul 4
  have hent : Tendsto (fun i => (X (L.subsequence (R.subsequence i))).entropy) atTop
      (𝓝 L.entropy) := L.entropy_converges.comp hn
  have hτ : MapCPConvergenceOn B 2 (fun i (p : ℝ × E4) =>
      4 * ((X (L.subsequence (R.subsequence i))).time -
        (t (L.subsequence (R.subsequence i)) + p.1)))
      (fun p => 4 * (L.age - p.1)) := by
    have h := mapCP_sub (mapCP_const_tendsto (K := B) (p := 2) hage4)
      (mapCP_const_seq (K := B) (p := 2) (fun p : ℝ × E4 => 4 * p.1))
      (Eventually.of_forall fun _ _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (Eventually.of_forall fun _ _ _ => contDiffAt_const.mul contDiffAt_fst)
      (fun _ _ => contDiffAt_const.mul contDiffAt_fst)
    exact mapCP_congr (by funext i p; ring) (by funext p; ring) h
  have hfm : MapCPConvergenceOn B 2 (fun i p => kR i p - (X (L.subsequence (R.subsequence
      i))).entropy)
      (fun p => kL p - L.entropy) :=
    mapCP_sub (R.potential_converges B hBc hBU 2) (mapCP_const_tendsto hent)
      (hkRs.mono fun i hi => hca hi) (hca hkLs)
      (Eventually.of_forall fun _ _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
  have hprod := MapCPConvergenceOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) hBc hτ hfm
    (fun _ _ => contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))
    (hca (hkLs.sub contDiffOn_const))
    (Eventually.of_forall fun _ _ _ =>
      contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.add contDiffAt_fst)))
    (hkRs.mono fun i hi => hca (hi.sub contDiffOn_const))
  simp only [ContinuousLinearMap.mul_apply'] at hprod
  have hsq (a : Fin k) := MapCPConvergenceOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) hBc
    ((R.coordinate_converges a) B hBc hBU 2) ((R.coordinate_converges a) B hBc hBU 2)
    (hca (hfLs a)) (hca (hfLs a)) ((hfRs a).mono fun i hi => hca hi)
    ((hfRs a).mono fun i hi => hca hi)
  simp only [ContinuousLinearMap.mul_apply'] at hsq
  have hsum := mapCP_sum Finset.univ (fun a _ => hsq a)
    ((eventually_all.mpr hfRs).mono fun i hi a _ x hx =>
      (hca (hi a) x hx).mul (hca (hi a) x hx))
    (fun a _ x hx => (hca (hfLs a) x hx).mul (hca (hfLs a) x hx))
  have hq2 : MapCPConvergenceOn B 2 qR qL := by
    have h := mapCP_sub hprod hsum
      (hkRs.mono fun i hi x hx => (contDiffAt_const.mul (contDiffAt_const.sub
        (contDiffAt_const.add contDiffAt_fst))).mul (hca (hi.sub contDiffOn_const) x hx))
      (fun x hx => (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).mul
        (hca (hkLs.sub contDiffOn_const) x hx))
      ((eventually_all.mpr hfRs).mono fun i hi x hx => ContDiffAt.sum fun a _ =>
        (hca (hi a) x hx).mul (hca (hi a) x hx))
      (fun x hx => ContDiffAt.sum fun a _ => (hca (hfLs a) x hx).mul (hca (hfLs a) x hx))
    refine mapCP_congr ?_ ?_ h
    · funext i p
      simp only [hqR, hkR, almostRadialPotential, ClosedUnitRicciSource.entropy, sq, mul_one]
    · funext p
      simp only [hqL, hkL, RadialWindow.radialPotential, sq]
  have hq0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, |qR i p - qL p| ≤ ε := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hq2 ε hε
    filter_upwards [eventually_ge_atTop k0] with i hi p hp
    have h := hk0 i hi 0 (by norm_num) p hp
    rwa [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hQ := uconv_slice_derivs hOo hBO (hqRs.mono fun i hi => hi.of_le (by simp))
    (hqLs.of_le (by simp)) hq2
  have hD12 (a : Fin k) := uconv_slice_derivs hOo hBO
    ((hfRs a).mono fun i hi => hi.of_le (by simp)) ((hfLs a).of_le (by simp))
    ((R.coordinate_converges a) B hBc hBU 2)
  -- the metric coefficients
  set Bi : ℕ → ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := fun i σ =>
    pullbackMetricCoefficients ((X (L.subsequence (R.subsequence i))).data.S.base.metric
      (t (L.subsequence (R.subsequence i)) + σ)) (L.chart (R.subsequence i) ∘ c.symm)
    with hBi
  set Binf : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := pullbackMetricCoefficients L.metric c.symm
    with hBinf
  have hBinfs : ContDiffOn ℝ ∞ Binf c.target :=
    contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs
  have hBis : ∀ᶠ i in atTop, ∀ σ, ContDiffOn ℝ ∞ (Bi i σ) W := by
    filter_upwards [hΨ] with i hi σ
    exact contDiffOn_pullback_metric_coefficients _ hWo hi.1
  set O4 : Set (ℝ × E4 × E4 × E4) := Ioo (-1) 1 ×ˢ (W ×ˢ univ) with hO4
  have hO4o : IsOpen O4 := isOpen_Ioo.prod (hWo.prod isOpen_univ)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ 1
      (rowMetricCoord (X (L.subsequence (R.subsequence i))).data.S.base.metric
        (t (L.subsequence (R.subsequence i))) (L.chart (R.subsequence i)) c) O4 := by
    filter_upwards [hΨ] with i hi
    let n := L.subsequence (R.subsequence i)
    have hJ := ChartScalar.contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hWo hi.1
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O4 :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O4
        (Ioo (t n - 1) (t n + 1) ×ˢ W) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  have hF₀ : ContDiffOn ℝ 1 (limitMetricCoord L.metric c) O4 := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => q.2.1) O4 :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hBinfs.comp hmap fun q hq => hWt hq.2.1).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  obtain ⟨hG0, hG1⟩ := uconv_coeff_derivs (Bi := Bi) (Binf := Binf) (fun _ _ => rfl)
    (fun _ => rfl) hO4o hFs hF₀ (R.metric_converges K' hK' hK'c 1) (D := B)
    (fun p hp u v hu hv => ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2,
      mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hK'L hp.2, mem_univ _⟩)
    (by filter_upwards [hBis] with i hi p hp
        exact ((hi p.1).contDiffAt (hWo.mem_nhds (hK'L hp.2))).differentiableAt (by simp))
    (fun p hp => (hBinfs.contDiffAt (c.open_target.mem_nhds (hBt p hp))).differentiableAt
      (by simp))
  -- continuity of the limit data on `B`
  have hC0 : ContinuousOn (fun p : ℝ × E4 => Binf p.2) B :=
    hBinfs.continuousOn.comp continuous_snd.continuousOn fun p hp => hBt p hp
  have hC1 : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ Binf p.2) B :=
    (hBinfs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp
      continuous_snd.continuousOn fun p hp => hBt p hp
  have hCs {F : ℝ × E4 → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
      ContinuousOn (fun p : ℝ × E4 => fderiv ℝ (fun v => F (p.1, v)) p.2) B ∧
        ∀ a b : Fin 4, ContinuousOn (fun p : ℝ × E4 =>
          iteratedFDeriv ℝ 2 (fun v => F (p.1, v)) p.2 ![basisVec a, basisVec b]) B := by
    have hd (p : ℝ × E4) (hp : p ∈ O) : DifferentiableAt ℝ F p :=
      (hF.contDiffAt (hOo.mem_nhds hp)).differentiableAt (by simp)
    refine ⟨?_, fun a b => ?_⟩
    · refine ContinuousOn.congr (f := fun p => (fderiv ℝ F p).comp sliceS) ?_
        fun p hp => fderiv_slice_eq (hd p (hBO hp))
      exact ((hF.continuousOn_fderiv_of_isOpen hOo (by simp)).mono hBO).clm_comp
        continuousOn_const
    · have hC3 : ContinuousOn (iteratedFDeriv ℝ 2 F) O :=
        (hF.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hOo.uniqueDiffOn).congr
          fun p hp => (iteratedFDerivWithin_of_isOpen 2 hOo hp).symm
      refine ContinuousOn.congr (f := fun p => iteratedFDeriv ℝ 2 F p
        ![sliceS (basisVec a), sliceS (basisVec b)]) ?_ fun p hp =>
          iteratedFDeriv_two_slice_eq hOo (hF.of_le (by simp)) (hBO hp) _ _
      exact (continuous_eval_const _).comp_continuousOn (hC3.mono hBO)
  have hqLc : ContinuousOn qL B := hqLs.continuousOn.mono hBO
  -- smoothness at the window times
  have hband (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      t n + σ ∈ Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) := by
    obtain ⟨-, h2, h3, h4, h5⟩ := hrows.time_bounds hage n
    constructor <;> linarith [hσ.1, hσ.2]
  have hrowsm (n : ℕ) (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y n a (t n + σ)) :=
    splitting_component_contMDiff ((hrows.split n).smooth a) (hband n σ hσ)
  have hqsm (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (almostRadialPotential (X n).data.S.base.metric
        (X n).kernel (X n).time 1 (X n).data.basepoint (y n) (t n + σ)) := by
    have hk := kernelPotential_contMDiff (X n).isKernel (hks n σ hσ).1 (hks n σ hσ).2 le_rfl
      (X n).data.basepoint
    exact (contMDiff_const.mul (hk.sub contMDiff_const)).sub
      (contMDiff_finsetSum fun a _ => (hrowsm n a σ hσ).pow 2)
  -- the limit data are smooth near `c⁻¹(K')`
  have hUo : IsOpen (c.symm '' R.nbhd) :=
    c.symm.isOpen_image_of_subset_source R.nbhd_open
      (by rw [c.symm_source]; exact R.nbhd_subset)
  have hmem (p : ℝ × E4) (hp : p ∈ B) : c.symm p.2 ∈ c.symm '' R.nbhd := ⟨p.2, hK' hp.2, rfl⟩
  have hlimsm (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R.coordinate a σ) (c.symm '' R.nbhd) := by
    have h := contMDiffOn_uncurry_of_chart hc R.nbhd_subset (R.coordinate_smooth a)
    exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨hσ, hx⟩
  have hqlimsm (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (R.radialPotential σ) (c.symm '' R.nbhd) := by
    have h := contMDiffOn_uncurry_of_chart (u := R.radialPotential) hc R.nbhd_subset hqLU
    exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨hσ, hx⟩
  have hlimd (a : Fin k) (p : ℝ × E4) (hp : p ∈ B) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (R.coordinate a p.1) (c.symm p.2) :=
    ((hlimsm a p.1 (Icc_subset_Ioo h0 h1 hp.1)).contMDiffAt
      (hUo.mem_nhds (hmem p hp))).mdifferentiableAt (by simp)
  have hqlimd (p : ℝ × E4) (hp : p ∈ B) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (R.radialPotential p.1) (c.symm p.2) :=
    ((hqlimsm p.1 (Icc_subset_Ioo h0 h1 hp.1)).contMDiffAt
      (hUo.mem_nhds (hmem p hp))).mdifferentiableAt (by simp)
  have _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have _ : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
  have hposL (p : ℝ × E4) (hp : p ∈ B) (v : E4) (hv : v ≠ 0) : 0 < Binf p.2 v v :=
    pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective (hBt p hp)) hv
  have hdetL (p : ℝ × E4) (hp : p ∈ B) (Y : E4 → ℝ) : (coordJet Binf Y p.2).1.det ≠ 0 :=
    coordJet_det_ne_zero (hposL p hp)
  have hcz (p : ℝ × E4) (hp : p ∈ B) : MDifferentiableAt (𝓡 4) (𝓡 4) c.symm p.2 :=
    hmd.mdifferentiableAt_symm (hBt p hp)
  -- the row integrands through the charts
  have hHrow : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialHessianIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
          =
        radJetNormSq (coordJet (Bi i p.1) (fun v => qR i (p.1, v)) p.2)
          (fun a l => fderiv ℝ (fun v => fR a i (p.1, v)) p.2 (basisVec l)) := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    exact radialChartHessianFormula _ (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      (Y := fun a => y (L.subsequence (R.subsequence i)) a (t (L.subsequence (R.subsequence i)) +
          p.1)) hdim.symm
      (hi.1.contMDiffAt (hWo.mem_nhds hz)) (hqsm _ p.1 hσ)
      (fun a => (hrowsm _ a p.1 hσ).mdifferentiableAt (by simp))
      (coordJet_det_ne_zero fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  have hErow : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialEnergyIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
          =
        |gramOfForm (Bi i p.1 p.2) (fderiv ℝ (fun v => qR i (p.1, v)) p.2)
          (fderiv ℝ (fun v => qR i (p.1, v)) p.2) - 4 * qR i p| := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    have hqd := (hqsm _ p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    exact congrArg (fun r => |r - 4 * qR i p|) (chartGradInner _ hdim.symm
      (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      ((hi.1.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp)) hqd hqd
      fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  have hProw (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialPairingIntegrand (y (L.subsequence (R.subsequence
          i))) a (t (L.subsequence (R.subsequence i)) + p.1)
          (L.chart (R.subsequence i) (c.symm p.2)) =
        |gramOfForm (Bi i p.1 p.2) (fderiv ℝ (fun v => qR i (p.1, v)) p.2)
          (fderiv ℝ (fun v => fR a i (p.1, v)) p.2)| := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    have hqd := (hqsm _ p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    have hyd := (hrowsm _ a p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    exact congrArg abs (chartGradInner _ hdim.symm
      (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      ((hi.1.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp)) hqd hyd
      fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  -- the limit defects through `c.symm`
  have hHlim (p : ℝ × E4) (hp : p ∈ B) :
      R.hessianDefect p.1 (c.symm p.2) =
        radJetNormSq (coordJet Binf (fun v => qL (p.1, v)) p.2)
          (fun a l => fderiv ℝ (fun v => fL a (p.1, v)) p.2 (basisVec l)) := by
    obtain ⟨F, hF, hFe⟩ := exists_smooth_germ hUo (hmem p hp)
      (hqlimsm p.1 (Icc_subset_Ioo h0 h1 hp.1))
    have hFe' : (fun v => F (c.symm v)) =ᶠ[𝓝 p.2] fun v => qL (p.1, v) :=
      (c.continuousAt_symm (hBt p hp)).eventually hFe
    have h := radialChartHessianFormula (E := E4) L.metric (Ψ := c.symm) (q := F)
      (Y := fun a => R.coordinate a p.1) (w := p.2) finrank_euclideanSpace_fin.symm
      (hcs.contMDiffAt (c.open_target.mem_nhds (hBt p hp))) hF (fun a => hlimd a p hp)
      (hdetL p hp _)
    unfold RadialWindow.hessianDefect
    rw [← hessTensorAt_congr_of_eventuallyEq L.metric hFe, h, coordJet_congr _ hFe']
  have hElim (p : ℝ × E4) (hp : p ∈ B) :
      R.energyDefect p.1 (c.symm p.2) =
        |gramOfForm (Binf p.2) (fderiv ℝ (fun v => qL (p.1, v)) p.2)
          (fderiv ℝ (fun v => qL (p.1, v)) p.2) - 4 * qL p| :=
    congrArg (fun r => |r - 4 * qL p|) (chartGradInner (E := E4) L.metric (Ψ := c.symm)
      (w := p.2) finrank_euclideanSpace_fin.symm (hcz p hp) (hqlimd p hp) (hqlimd p hp)
      (hposL p hp))
  have hPlim (a : Fin k) (p : ℝ × E4) (hp : p ∈ B) :
      R.pairingDefect a p.1 (c.symm p.2) =
        |gramOfForm (Binf p.2) (fderiv ℝ (fun v => qL (p.1, v)) p.2)
          (fderiv ℝ (fun v => fL a (p.1, v)) p.2)| :=
    congrArg abs (chartGradInner (E := E4) L.metric (Ψ := c.symm)
      (w := p.2) finrank_euclideanSpace_fin.symm (hcz p hp) (hqlimd p hp) (hlimd a p hp)
      (hposL p hp))
  -- uniform convergence
  have hGT (q₀ : ℝ × E4) (hq₀ : q₀ ∈ B) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) => Bi i p.1 p.2) (f := fun p => Binf p.2)
    (fun ε hε => (hG0 ε hε).mono fun i hi p hp => by rw [dist_eq_norm]; exact hi p hp)
    (hC0 q₀ hq₀)
  have hlT {FR : ℕ → ℝ × E4 → ℝ} {FL : ℝ × E4 → ℝ}
      (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
        ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
      (hC : ContinuousOn (fun p : ℝ × E4 => fderiv ℝ (fun v => FL (p.1, v)) p.2) B)
      (q₀ : ℝ × E4) (hq₀ : q₀ ∈ B) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × E4) => fderiv ℝ (fun v => FR i (p.1, v)) p.2)
    (f := fun p => fderiv ℝ (fun v => FL (p.1, v)) p.2)
    (fun ε hε => (hD1 ε hε).mono fun i hi p hp => by rw [dist_eq_norm]; exact hi p hp)
    (hC q₀ hq₀)
  have hcG (q₀ : ℝ × E4) (hq₀ : q₀ ∈ B) (l l' : E4 →L[ℝ] ℝ) :
      ContinuousAt (fun r : (E4 →L[ℝ] E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ) =>
        gramOfForm r.1 r.2.1 r.2.2) (Binf q₀.2, l, l') := by
    obtain ⟨eL, heL⟩ := exists_equiv_of_injective (Binf q₀.2)
      (injective_of_pos (hposL q₀ hq₀))
    have hc' := continuousAt_gramOfForm eL l l'
    rw [heL] at hc'
    exact hc'
  have hHall : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialHessianIntegrand (y (L.subsequence
          (R.subsequence i))) (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.hessianDefect p.1 (c.symm p.2)| ≤ η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    obtain ⟨hT, hCw⟩ := tendsto_coordJet_of_uniform hq₀ hG0 hG1 hQ.1 hQ.2 hC0 hC1
      (hCs hqLs).1 (hCs hqLs).2
    have hYT := tendsto_pi_nhds.2 fun a => tendsto_fderiv_basis hq₀ (hD12 a).1 (hCs (hfLs a)).1
    have hYC : ContinuousWithinAt (fun p : ℝ × E4 => fun a (l : Fin 4) =>
        fderiv ℝ (fun v => fL a (p.1, v)) p.2 (basisVec l)) B q₀ :=
      continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun l =>
        ((hCs (hfLs a)).1.clm_apply continuousOn_const) q₀ hq₀
    have h1 := tendsto_radJetNormSq hT hYT (hdetL q₀ hq₀ _)
    have h2 := (tendsto_radJetNormSq hCw.tendsto hYC.tendsto (hdetL q₀ hq₀ _)).comp
      (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      hHrow.prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hHlim p.2 hp2.2]
    exact hp1
  have hEall : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialEnergyIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.energyDefect p.1 (c.symm p.2)| ≤ η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    have hc' := hcG q₀ hq₀ (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
      (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
    have hqT := tendsto_prod_nhdsWithin_of_uniform (F := qR) (f := qL)
      (fun ε hε => (hq0 ε hε).mono fun i hi p hp => by rw [Real.dist_eq]; exact hi p hp)
      (hqLc q₀ hq₀)
    have hl := hlT hQ.1 (hCs hqLs).1 q₀ hq₀
    have h1 := ((hc'.tendsto.comp ((hGT q₀ hq₀).prodMk_nhds (hl.prodMk_nhds hl))).sub
      (hqT.const_mul 4)).abs
    have h2 := (((hc'.tendsto.comp ((hC0 q₀ hq₀).tendsto.prodMk_nhds
      (((hCs hqLs).1 q₀ hq₀).tendsto.prodMk_nhds ((hCs hqLs).1 q₀ hq₀).tendsto))).sub
      ((hqLc q₀ hq₀).tendsto.const_mul 4)).abs).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      hErow.prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hElim p.2 hp2.2]
    exact hp1
  have hPall (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialPairingIntegrand (y (L.subsequence
          (R.subsequence i))) a (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.pairingDefect a p.1 (c.symm p.2)| ≤
        η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    have hc' := hcG q₀ hq₀ (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
      (fderiv ℝ (fun v => fL a (q₀.1, v)) q₀.2)
    have hl := hlT hQ.1 (hCs hqLs).1 q₀ hq₀
    have hla := hlT (hD12 a).1 (hCs (hfLs a)).1 q₀ hq₀
    have h1 := (hc'.tendsto.comp ((hGT q₀ hq₀).prodMk_nhds (hl.prodMk_nhds hla))).abs
    have h2 := ((hc'.tendsto.comp ((hC0 q₀ hq₀).tendsto.prodMk_nhds
      (((hCs hqLs).1 q₀ hq₀).tendsto.prodMk_nhds
        ((hCs (hfLs a)).1 q₀ hq₀).tendsto))).abs).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      (hProw a).prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hPlim a p.2 hp2.2]
    exact hp1
  filter_upwards [hHall, hEall, eventually_all.mpr hPall] with i hH hE hP σ hσ x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨hH (σ, z) ⟨hσ, hz⟩, hE (σ, z) ⟨hσ, hz⟩, fun a => hP a (σ, z) ⟨hσ, hz⟩⟩

end Integrand

end RadialChartIntegrand
end RicciFlow.Bamler.Structure
