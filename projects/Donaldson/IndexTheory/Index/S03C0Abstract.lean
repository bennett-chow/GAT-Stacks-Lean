import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: the abstract approximation argument

`sup_sq_le_of_approximation` is the passage to the limit in the C⁰ estimate, stated for
abstract carriers so that its instantiation with Codex's completed spaces is checked by the
kernel only (see `S03C0Full`). Informally:

* smooth coefficients `α` (dense image `eA α` in the coefficient space `A`) and smooth spinors
  `s` (dense image `e5 s` in H5, with `t54 : H5 → H4`, `e4 s = t54 (e5 s)`);
* the completed Dirac map `d : A × H4 → H3⁻` and curvature residual `f : A × H4 → R`, both
  continuous; every Dirac zero `d (a, ψ) = 0` lifts to H5 (`hreg`);
* the smooth Dirac operator `Dp α s` agrees in L2 with `d (eA α, e4 s)` (`hagreeD`) and splits in
  H4 as `Tref s + Vp (eA α) (e4 s)` with `Tref` Lipschitz for the H5 norm and `Vp` jointly
  continuous (`hsplit`); the smooth `Dm α` is bounded H4 → H3 with a jointly continuous
  coefficient part (`hDm`);
* sup functionals: `supS s ≤ Kp ‖e3p s‖`, `supS s = supP (e4 s)` with `supP` continuous on H4,
  `supR r = supZ (e3z r)` with `supZ` continuous on H3, and the smooth residual agrees in L2
  with `f (eA α, e4 s)` (`hagreeR`);
* the smooth inequality `supS s ² ≤ 2 supS (Dm α (Dp α s)) supS s + c + 2 supR (res α s) ²`.

Conclusion: `d (a, ψ) = 0 → f (a, ψ) = η → supP ψ ² ≤ c + 2 supZ η ²`.
-/
noncomputable section
namespace IndexTheory.Index.S03C0
open Filter Topology

/-- A sequence `T (s n)` is Cauchy when `T` is Lipschitz for `e` and `e (s n)` converges. -/
theorem cauchySeq_of_lipschitz {S X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (T : S → X) (e : S → Y) (K : ℝ) (hT : ∀ s s', ‖T s - T s'‖ ≤ K * ‖e s - e s'‖)
    {s : ℕ → S} {y : Y} (hs : Tendsto (fun n => e (s n)) atTop (𝓝 y)) :
    CauchySeq fun n => T (s n) := by
  have hc := hs.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  obtain ⟨N, hN⟩ := hc (ε / (|K| + 1)) (div_pos hε hK)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 := hT (s n) (s N)
  have h3 : K * ‖e (s n) - e (s N)‖ ≤ |K| * ‖e (s n) - e (s N)‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
  have h4 : |K| * ‖e (s n) - e (s N)‖ ≤ |K| * (ε / (|K| + 1)) :=
    mul_le_mul_of_nonneg_left h1.le (abs_nonneg K)
  have h5 : |K| * (ε / (|K| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith [abs_nonneg K]
  linarith

/-- **The abstract C⁰ passage to the limit.** -/
theorem sup_sq_le_of_approximation
    {Sα S T Rs A P5 P4 N4 N3 P3 Pq Z R Ln Lz : Type*}
    [TopologicalSpace A] [NormedAddCommGroup P5] [TopologicalSpace P4]
    [NormedAddCommGroup N4] [TopologicalSpace N3] [Zero N3]
    [NormedAddCommGroup P3] [NormedAddCommGroup Pq] [TopologicalSpace Z] [TopologicalSpace R]
    [TopologicalSpace Ln] [Zero Ln]
    (eA : Sα → A) (e5 : S → P5) (t54 : P5 → P4) (e4 : S → P4)
    (d : A × P4 → N3) (f : A × P4 → R)
    (Dp : Sα → S → T) (e4n : T → N4) (incN4 : N4 → Ln) (incN3 : N3 → Ln)
    (Tref : S → N4) (Vp : A → P4 → N4)
    (Dm : Sα → T → S) (e3p : S → P3) (Wm : A → N4 → Pq)
    (supS : S → ℝ) (supP : P4 → ℝ)
    (res : Sα → S → Rs) (supR : Rs → ℝ) (e3z : Rs → Z) (coeR : R → Z) (supZ : Z → ℝ)
    (incZ : Z → Lz) (c : ℝ)
    (hseqA : ∀ a : A, ∃ α : ℕ → Sα, Tendsto (fun n => eA (α n)) atTop (𝓝 a))
    (hseq5 : ∀ v : P5, ∃ s : ℕ → S, Tendsto (fun n => e5 (s n)) atTop (𝓝 v))
    (ht54 : Continuous t54) (he4 : ∀ s, t54 (e5 s) = e4 s)
    (hd : Continuous d) (hf : Continuous f)
    (hreg : ∀ a ψ, d (a, ψ) = 0 → ∃ v : P5, t54 v = ψ)
    (hN4 : CompleteSpace N4) (hLn : T2Space Ln)
    (hincN4 : Continuous incN4) (hinj : Function.Injective incN4) (hincN3 : Continuous incN3)
    (hz3 : incN3 0 = 0) (hz4 : incN4 0 = 0)
    (hagreeD : ∀ α s, incN3 (d (eA α, e4 s)) = incN4 (e4n (Dp α s)))
    (hTref : ∃ K5 : ℝ, ∀ s s', ‖Tref s - Tref s'‖ ≤ K5 * ‖e5 s - e5 s'‖)
    (hVp : Continuous fun p : A × P4 => Vp p.1 p.2)
    (hsplit : ∀ α s, e4n (Dp α s) = Tref s + Vp (eA α) (e4 s))
    (hWm : Continuous fun p : A × N4 => Wm p.1 p.2) (hWm0 : ∀ a, Wm a 0 = 0)
    (hDm : ∃ K4 : ℝ, ∀ α t, ‖e3p (Dm α t)‖ ≤ K4 * ‖e4n t‖ + ‖Wm (eA α) (e4n t)‖)
    (hsup0 : ∀ s, 0 ≤ supS s) (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : ∀ s, supS s ≤ Kp * ‖e3p s‖)
    (hsupP : Continuous supP) (hsupPS : ∀ s, supP (e4 s) = supS s)
    (hcoeR : Continuous coeR) (hsupZ : Continuous supZ) (hsupR : ∀ r, supZ (e3z r) = supR r)
    (hinjZ : Function.Injective incZ)
    (hagreeR : ∀ α s, incZ (coeR (f (eA α, e4 s))) = incZ (e3z (res α s)))
    (hsmooth : ∀ α s,
      supS s ^ 2 ≤ 2 * supS (Dm α (Dp α s)) * supS s + c + 2 * supR (res α s) ^ 2)
    (a : A) (ψ : P4) (η : R) (hD : d (a, ψ) = 0) (hF : f (a, ψ) = η) :
    supP ψ ^ 2 ≤ c + 2 * supZ (coeR η) ^ 2 := by
  have := hN4
  have := hLn
  obtain ⟨v, hv⟩ := hreg a ψ hD
  obtain ⟨α, hα⟩ := hseqA a
  obtain ⟨s, hs⟩ := hseq5 v
  obtain ⟨K5, hK5⟩ := hTref
  obtain ⟨K4, hK4⟩ := hDm
  -- H4 convergence of the spinors
  have h4 : Tendsto (fun n => e4 (s n)) atTop (𝓝 ψ) := by
    have := (ht54.tendsto v).comp hs
    rw [hv] at this
    exact this.congr fun n => he4 (s n)
  have hpair : Tendsto (fun n => (eA (α n), e4 (s n))) atTop (𝓝 (a, ψ)) := hα.prodMk_nhds h4
  -- (1) the sup norms of the spinors
  have hM : Tendsto (fun n => supS (s n)) atTop (𝓝 (supP ψ)) :=
    ((hsupP.tendsto ψ).comp h4).congr fun n => hsupPS (s n)
  -- (2) the sup norms of the residuals
  have hR : Tendsto (fun n => supR (res (α n) (s n))) atTop (𝓝 (supZ (coeR η))) := by
    have hf' := ((hsupZ.comp hcoeR).comp hf).tendsto (a, ψ)
    rw [Function.comp_apply, Function.comp_apply, hF] at hf'
    refine (hf'.comp hpair).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← hsupR, hinjZ (hagreeR (α n) (s n))]
  -- (3) the Dirac images tend to zero in H4
  set w : ℕ → N4 := fun n => e4n (Dp (α n) (s n)) with hw
  have hcT : CauchySeq fun n => Tref (s n) := cauchySeq_of_lipschitz Tref e5 K5 hK5 hs
  obtain ⟨L₁, hL₁⟩ := cauchySeq_tendsto_of_complete hcT
  have hVpn : Tendsto (fun n => Vp (eA (α n)) (e4 (s n))) atTop (𝓝 (Vp a ψ)) :=
    (hVp.tendsto (a, ψ)).comp hpair
  have hwL : Tendsto w atTop (𝓝 (L₁ + Vp a ψ)) :=
    (hL₁.add hVpn).congr fun n => (hsplit (α n) (s n)).symm
  have hinc : Tendsto (fun n => incN4 (w n)) atTop (𝓝 (incN4 0)) := by
    have := ((hincN3.comp hd).tendsto (a, ψ)).comp hpair
    simp only [Function.comp_apply, hD, hz3, ← hz4] at this
    exact this.congr fun n => hagreeD (α n) (s n)
  have hL0 : L₁ + Vp a ψ = 0 :=
    hinj (tendsto_nhds_unique ((hincN4.tendsto _).comp hwL) hinc)
  rw [hL0] at hwL
  have hwn : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hwL.norm
  -- (4) the sup norms of D⁻ D⁺ s tend to zero
  have hWn : Tendsto (fun n => ‖Wm (eA (α n)) (w n)‖) atTop (𝓝 0) := by
    have := ((hWm.tendsto (a, 0)).comp (hα.prodMk_nhds hwL)).norm
    simpa only [Function.comp_apply, hWm0, norm_zero] using this
  have hD0 : Tendsto (fun n => supS (Dm (α n) (Dp (α n) (s n)))) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => Kp * (K4 * ‖w n‖ + ‖Wm (eA (α n)) (w n)‖)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hwn.const_mul K4 |>.add hWn).const_mul Kp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => hsup0 _) (fun n => ?_)
    have h1 := hKp (Dm (α n) (Dp (α n) (s n)))
    have h2 := hK4 (α n) (Dp (α n) (s n))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hKp0)
  -- (5) the limit of the smooth inequality
  have hlim := hM.pow 2
  have hrhs : Tendsto (fun n => 2 * supS (Dm (α n) (Dp (α n) (s n))) * supS (s n) + c +
      2 * supR (res (α n) (s n)) ^ 2) atTop (𝓝 (2 * 0 * supP ψ + c + 2 * supZ (coeR η) ^ 2)) :=
    (((hD0.const_mul 2).mul hM).add tendsto_const_nhds).add ((hR.pow 2).const_mul 2)
  have := le_of_tendsto_of_tendsto' hlim hrhs fun n => hsmooth (α n) (s n)
  simpa only [mul_zero, zero_mul, zero_add] using this

/-- The bound in existential form. -/
theorem exists_sup_le_of_approximation {A P4 N3 R Z : Type*} [Zero N3]
    (d : A × P4 → N3) (f : A × P4 → R) (supP : P4 → ℝ) (coeR : R → Z) (supZ : Z → ℝ) (c : ℝ)
    (h : ∀ a ψ η, d (a, ψ) = 0 → f (a, ψ) = η → supP ψ ^ 2 ≤ c + 2 * supZ (coeR η) ^ 2)
    (η : R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ψ, d (a, ψ) = 0 → f (a, ψ) = η → supP ψ ≤ B := by
  refine ⟨Real.sqrt (c + 2 * supZ (coeR η) ^ 2), Real.sqrt_nonneg _, fun a ψ hD hF => ?_⟩
  exact (le_abs_self _).trans (Real.abs_le_sqrt (h a ψ η hD hF))

/-! ### Generic helpers used to instantiate the hypotheses -/

/-- A dense range in a Fréchet–Urysohn space is sequentially dense. -/
theorem exists_seq_of_denseRange {S X : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X]
    {e : S → X} (h : DenseRange e) (x : X) :
    ∃ s : ℕ → S, Tendsto (fun n => e (s n)) atTop (𝓝 x) := by
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp (h x)
  choose s hs using hy
  exact ⟨s, ht.congr fun n => (hs n).symm⟩

/-- A bounded linear composite is Lipschitz. -/
theorem lipschitz_of_linear_bound {S U X Y : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup U] [Module ℂ U] [NormedAddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup Y] [Module ℂ Y]
    (L : S →ₗ[ℂ] U) (E : U →ₗ[ℂ] X) (e : S →ₗ[ℂ] Y)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ‖E (L s)‖ ≤ K * ‖e s‖) :
    ∃ K : ℝ, ∀ s s', ‖E (L s) - E (L s')‖ ≤ K * ‖e s - e s'‖ := by
  obtain ⟨K, -, hK⟩ := h
  refine ⟨K, fun s s' => ?_⟩
  have := hK (s - s')
  rwa [map_sub, map_sub, map_sub] at this

/-- The affine split `E (Dp α s) = E (Dref s) + V (eA α) (e4 s)` from the smooth agreement of the
completed coefficient family `V` with `E ∘ (Dp α - Dref)`. -/
theorem split_of_family {Sα S U X A Y : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
    (E : U →ₗ[ℂ] X) (Dp : Sα → S →ₗ[ℂ] U) (Dref : S →ₗ[ℂ] U) (eA : Sα → A) (e4 : S → Y)
    (V : A → Y → X) (hV : ∀ α s, V (eA α) (e4 s) = E ((Dp α - Dref) s)) :
    ∀ α s, E (Dp α s) = E (Dref s) + V (eA α) (e4 s) := by
  intro α s
  rw [hV, LinearMap.sub_apply, map_sub, add_sub_cancel]

/-- The H4 → H3 bound of `Dm α = Dmref + (Dm α - Dmref)`, the coefficient part measured in H4. -/
theorem minus_bound_of_family {Sα S T N P3 P4 A : Type*} [NormedAddCommGroup N] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup T] [Module ℂ T] [NormedAddCommGroup P3] [Module ℂ P3]
    [NormedAddCommGroup P4] [Module ℂ P4]
    (E3 : S →ₗ[ℂ] P3) (E4 : S →ₗ[ℂ] P4) (t43 : P4 → P3) (ht43 : ∀ x, ‖t43 x‖ ≤ ‖x‖)
    (hE : ∀ s, t43 (E4 s) = E3 s)
    (Dm : Sα → T →ₗ[ℂ] S) (Dmref : T →ₗ[ℂ] S) (e4n : T → N) (eA : Sα → A)
    (V : A → N → P4) (hV : ∀ α t, V (eA α) (e4n t) = E4 ((Dm α - Dmref) t))
    (h4 : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖E3 (Dmref t)‖ ≤ K * ‖e4n t‖) :
    ∃ K : ℝ, ∀ α t, ‖E3 (Dm α t)‖ ≤ K * ‖e4n t‖ + ‖V (eA α) (e4n t)‖ := by
  obtain ⟨K, -, hK⟩ := h4
  refine ⟨K, fun α t => ?_⟩
  have hs : E3 (Dm α t) = E3 (Dmref t) + E3 ((Dm α - Dmref) t) := by
    rw [LinearMap.sub_apply, map_sub, add_sub_cancel]
  have hv : ‖E3 ((Dm α - Dmref) t)‖ ≤ ‖V (eA α) (e4n t)‖ := by
    rw [hV, ← hE]
    exact ht43 _
  rw [hs]
  exact (norm_add_le _ _).trans (add_le_add (hK t) hv)

section Family
/-- The real normed structure of a complex normed space (as in Codex's family files). -/
@[reducible] def realOfComplex (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z
attribute [local instance] realOfComplex

/-- A real-linear family of complex-linear maps is jointly continuous. -/
theorem continuous_family {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (V : X →L[ℝ] (Y →L[ℂ] Z)) : Continuous fun p : X × Y => V p.1 p.2 :=
  (V.continuous.comp continuous_fst).clm_apply continuous_snd

/-- A family of linear maps vanishes at zero. -/
theorem family_apply_zero {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (V : X →L[ℝ] (Y →L[ℂ] Z)) (x : X) : V x 0 = 0 :=
  map_zero (V x)
end Family

/-- Weak form of a uniform lifting statement: forget the bound and the uniqueness. -/
theorem lift_of_uniform {A B Lp Ln N4 P5 : Type*} [Norm A] {r : A → B}
    {G : B → Set (Lp × Ln)} {incN4 : N4 → Ln} {inc5 : P5 → Lp}
    {Q : ℝ → A → Lp → N4 → P5 → Prop}
    (h : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧ ∀ β : A, ‖β‖ ≤ R →
      ∀ u f, (u, incN4 f) ∈ G (r β) → ∃! v, inc5 v = u ∧ Q K β u f v) :
    ∀ β u f, (u, incN4 f) ∈ G (r β) → ∃ v, inc5 v = u := by
  intro β u f hm
  obtain ⟨K, -, hK⟩ := h (max ‖β‖ 0) (le_max_right _ _)
  obtain ⟨v, ⟨hv, -⟩, -⟩ := hK β (le_max_left _ _) u f hm
  exact ⟨v, hv⟩

/-- **Abstract regularity step.** A zero of an H4 Dirac map `D4` whose L2 image is an H1 Dirac
family `D1` lies in the transpose graph with zero right side, hence lifts to H5. -/
theorem lift_abstract {A B P4 P5 N3 N4 Lp Ln H1 : Type*} [Zero N3] [Zero N4] [Zero Ln]
    (D4 : A → P4 → N3) (r : A → B) (t41 : P4 → H1) (D1 : B → H1 → Ln) (incN3 : N3 → Ln)
    (inc4 : P4 → Lp) (inc5 : P5 → Lp) (t54 : P5 → P4) (incN4 : N4 → Ln)
    (G : B → Set (Lp × Ln)) (inc1 : H1 → Lp)
    (hincl : ∀ x ψ, incN3 (D4 x ψ) = D1 (r x) (t41 ψ))
    (h0 : incN3 0 = 0) (hN40 : incN4 0 = 0)
    (hmem : ∀ β u f, (u, f) ∈ G β ↔ ∃ v, inc1 v = u ∧ D1 β v = f)
    (h14 : ∀ ψ, inc1 (t41 ψ) = inc4 ψ)
    (hlift : ∀ β u f, (u, incN4 f) ∈ G (r β) → ∃ v, inc5 v = u)
    (h54 : ∀ v, inc5 v = inc4 (t54 v)) (hinj : Function.Injective inc4) :
    ∀ x ψ, D4 x ψ = 0 → ∃ v, t54 v = ψ := by
  intro x ψ hD
  have hD1 : D1 (r x) (t41 ψ) = 0 := by rw [← hincl, hD, h0]
  have hg : (inc4 ψ, incN4 0) ∈ G (r x) := by
    rw [hN40, hmem]
    exact ⟨t41 ψ, h14 ψ, hD1⟩
  obtain ⟨v, hv⟩ := hlift x (inc4 ψ) 0 hg
  exact ⟨v, hinj ((h54 v).symm.trans hv)⟩

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
