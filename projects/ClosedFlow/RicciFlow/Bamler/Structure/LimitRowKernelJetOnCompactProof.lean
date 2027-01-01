/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalJetChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongPotentialEquicont

/-! # The kernel jet on compacta of `ℛ*` over a coordinate-ball child (child J-kernel)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `eq_tdrrm_q_bound` (l.5827).

`limitRowKernelJetOnCompact_of_children` proves `LimitRowKernelJetOnCompactStatement`
(`WeakBckwdsDevRowRadialLocalJetChildren.lean`) over one child (**open**),
`LimitRowKernelJetChartBallStatement`: the same three bounds at the chart points of a closed
coordinate ball `B̄(w, ε)` whose double `B(w, 2ε)` lies in the chart region of `ℛ*`.

Proved here: the localization. Every `θ ∈ Q ⊆ ℛ*` lies in a regular chart `c` with interior
time (`exists_regularChart_interior`); with the atlas chart `c'` at its chart point, the chart
region of `ℛ*` is open (`isOpen_limitRowStar`), so it contains a ball `B(w, 2ε)` about
`w = (t(θ), c' y)`; the chart image of `B(w, ε)` is a space-time neighbourhood of `θ`
(open embedding of `c`), and compactness (`limitRowKernelJet_of_local`) gives one bound on `Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Compactness -/

/-- **Eventual bounds on a compact set from local ones**, for properties monotone in the bound. -/
theorem limitRowKernelJet_of_local {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) {P : ℕ → X → ℝ → Prop}
    (hmono : ∀ k x B B', B ≤ B' → P k x B → P k x B')
    (h : ∀ x ∈ Q, ∃ N ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ y ∈ N, P k y B) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ y ∈ Q, P k y B := by
  refine hQ.induction_on (p := fun S => ∃ B : ℝ, ∀ᶠ k in atTop, ∀ y ∈ S, P k y B)
    ⟨0, Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨B, hB⟩
    exact ⟨B, hB.mono fun k hk y hy => hk y (hST hy)⟩
  · rintro S T ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
    refine ⟨max B₁ B₂, (h₁.and h₂).mono fun k hk y hy => ?_⟩
    rcases hy with hy | hy
    · exact hmono k y _ _ (le_max_left _ _) (hk.1 y hy)
    · exact hmono k y _ _ (le_max_right _ _) (hk.2 y hy)
  · intro x hx
    obtain ⟨N, hN, B, hB⟩ := h x hx
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, B, hB⟩

/-! ## The jet bound on a coordinate ball -/

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The three kernel jet bounds of `LimitRowKernelJetOnCompactStatement` at a point `θ` of the
limit, for the row `k` and the constant `B`. -/
def LimitRowKernelJetAt (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (k : ℕ)
    (θ : R.flow.SpaceTime) (B : ℝ) : Prop :=
  (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (D.map k θ) ((Z (φ k)).T + (θ.time : ℝ)) ≤ B ∧
    |(Z (φ k)).kernelRate (D.map k θ) (θ.time : ℝ)| ≤ B ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) (D.map k θ),
      |mvfderiv 𝓘(ℝ, E) (fun x' => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x'
        ((Z (φ k)).T + (θ.time : ℝ))) (D.map k θ) v| ≤
      B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))).inner
        (D.map k θ) v v)

/-- The jet bounds are monotone in the constant. -/
theorem LimitRowKernelJetAt.mono {D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id}
    {k : ℕ} {θ : R.flow.SpaceTime} {B B' : ℝ} (h : LimitRowKernelJetAt D k θ B) (hB : B ≤ B') :
    LimitRowKernelJetAt D k θ B' :=
  ⟨h.1.trans hB, h.2.1.trans hB,
    fun v => (h.2.2 v).trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))⟩

end Glued

/-! ## The child and the assembly -/

variable (E) in
/-- **Child (J-ball-jet): the kernel jet on a coordinate ball.** For glued maps `D` along the
whole sequence, a regular chart `c`, an atlas chart `c'` and a ball `B(w, 2ε)` in the chart region
of `ℛ*`, there is `B` with, eventually in `k`, the three jet bounds `LimitRowKernelJetAt D k θ B`
at every chart point `θ = c(c'⁻¹ z, σ)`, `(σ, z) ∈ B̄(w, ε)`.

*Why true (route; the first steps compiled in a draft).* Let `Ψ_k = lrstRead (D.map k) p_k c c'`
and `Φ_k(σ, z) = K_k(p, T; Ψ_k(σ, z), T + σ)` (the read of `density_joint`).
1. *Smooth limit.* On `O = B(w, 3ε/2)` the limit read `lrstChartFun c D.densityLimit` equals the
   read of `limitRowStarDensity` (`densityLimit_eq_of_mem_star`), which is `C^∞` on `O` by
   `isConjugateHeatOn_regularPartConjugateDensity` on `[w.1 - 3ε/2, w.1 + 3ε/2]` (`jointSmooth`);
   so it and its `fderiv` are bounded on `B̄(w, ε)` by `C₀`, `C₁`.
2. *`C¹` bounds.* `density_joint` at order `1` on `B̄(w, ε)`; eventually `B̄(w, ε)` lies in the
   chart region of `D.domain k` (`exhausts` on its chart image), where `Ψ_k` is smooth
   (`joint_smooth`) and `Φ_k` agrees near each point with `q ↦ K(Ψ_k q, T + q.1)`; so
   `|Φ_k| ≤ C₀ + 1` and `‖DΦ_k‖ ≤ C₁ + 1` (`fderiv_fun_sub`, `norm_iteratedFDeriv_one`).
3. *Chain rule.* `KernelSmoothOn.contMDiffOn_fixed_pole`, `mfderiv_prod_eq_add_apply` and
   `IsEvolvingHeatKernel.adjoint_hasDerivAt` give
   `D(K(Ψ_k ·, T + ·.1))_q(τ, u) = τ · kernelRate (Ψ_k q) q.1 + d_xK(dΨ_k(q)(τ, u))`.
4. *Transfer.* `chartLower` gives `λ |u|² ≤ g(d_zΨ_k u, d_zΨ_k u)`, so `d_zΨ_k` is invertible
   (`wcf_isInvertible_of_coercive`, `dim_eq`) and `|d_xK(v)| ≤ (C₁ + 1) λ^{-1/2} |v|_g`;
   `chartField` with `δ = 1` gives `X` with `dΨ_k(1, X) = 0`, `|X| ≤ 1`, so
   `|kernelRate| = |DΦ_k(1, X)| ≤ C₁ + 1`. Take `B = max (C₀ + 1) (max (C₁ + 1) ((C₁ + 1) / √λ))`.

*Refute check.* Static flat rows with `D` the identity: `K` is a Gaussian and all three
quantities are bounded on compact coordinate balls at times in `(a, 0)`. -/
def LimitRowKernelJetChartBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowKernelJetAt D k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B

/-- **(J-kernel) over the coordinate-ball child.** See the module docstring. -/
theorem limitRowKernelJetOnCompact_of_children
    (hB : LimitRowKernelJetChartBallStatement.{u} E) :
    LimitRowKernelJetOnCompactStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D Q hQc hQs
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo := isOpen_limitRowStar hR hS hI hIn hcompat
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hR]
    exact Iic_mem_nhds ht
  obtain ⟨B₀, hB₀⟩ := limitRowKernelJet_of_local hQc
    (P := fun k θ B => LimitRowKernelJetAt D k θ B)
    (fun _ _ _ _ hBB' h => LimitRowKernelJetAt.mono h hBB') fun θ hθ => by
      have hθs := hQs hθ
      have hθ0 : (θ.time : ℝ) < 0 := by
        obtain ⟨hsw, -⟩ := hθs
        exact hsw.2
      obtain ⟨c, y, hs, hint, hcy⟩ := MetricFlow.exists_regularChart_interior
        (D.star_subset_regular hθs) (hkey _ hθ0)
      have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) y ∈
          atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ y
      set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y with hc'def
      have hy : y ∈ c'.source := mem_chart_source _ y
      have hwreg : ((θ.time : ℝ), c' y) ∈
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        refine ⟨hint, c'.map_source hy, fun h => ?_⟩
        change c.toSpaceTime (c'.symm (c' y), ⟨(θ.time : ℝ), h⟩) ∈
          limitRowStar Z φ R C M a hI hIn hcompat
        rw [c'.left_inv hy, show c.toSpaceTime (y, ⟨(θ.time : ℝ), h⟩) = θ from hcy]
        exact hθs
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c c' hSo) _ hwreg
      have hball : Metric.ball ((θ.time : ℝ), c' y) (2 * (r / 2)) ⊆
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        rwa [show 2 * (r / 2) = r by ring]
      obtain ⟨B, hB'⟩ := hB Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' _ (r / 2)
        (half_pos hr) hball
      set S : Set (c.Carrier × c.times) := (c'.source ×ˢ univ) ∩
        (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1)) ⁻¹'
          Metric.ball ((θ.time : ℝ), c' y) (r / 2) with hSdef
      have hSopen : IsOpen S := by
        have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
            (c'.source ×ˢ univ) :=
          (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
            (c'.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1)
        exact hcont.isOpen_inter_preimage (c'.open_source.prod isOpen_univ) Metric.isOpen_ball
      have hθS : (y, (⟨θ.time, hs⟩ : c.times)) ∈ S :=
        ⟨⟨hy, mem_univ _⟩, Metric.mem_ball_self (half_pos hr)⟩
      refine ⟨c.toSpaceTime '' S,
        (c.isOpenEmbedding_toSpaceTime.isOpenMap S hSopen).mem_nhds ⟨_, hθS, hcy⟩, B, ?_⟩
      filter_upwards [hB'] with k hk
      rintro _ ⟨⟨y', τ⟩, ⟨⟨hy', -⟩, hτ⟩, rfl⟩
      have h := hk ((τ : ℝ), c' y') (Metric.ball_subset_closedBall hτ) τ.2
      simp only [c'.left_inv hy'] at h
      exact h
  exact ⟨B₀, hB₀⟩

end RicciFlow.Bamler.Structure
