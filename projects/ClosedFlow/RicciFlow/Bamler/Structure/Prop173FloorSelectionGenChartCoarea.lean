/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChartEnergy

/-! # The chart coarea inequality, over its local form

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, lines
6942–6975.

This file proves the frozen `SplitFiberChartCoareaStatementGen E n`
(`Prop173FloorSelectionGenChartEnergy`) from one named child,
`SplitFiberChartCoareaLocalStatementGen` (the same inequality on a small parameter ball about
each point of `B(0, R)`, for every continuous weight `w ≥ 0`).

Proved here (the cover and exhaustion assembly):

* the area density `J_Φ = √det(⟨∂_iΦ, ∂_jΦ⟩)` is continuous on `B(0, R)`;
* the right side `L(w) = liminf_{ρ → 0+} (2ρ)^{-k} ∫_{U ∩ {|y - a|_∞ < ρ}} w |ω_k|` is
  superadditive: `∑ L(wᵢ) ≤ L(w)` when `wᵢ ≥ 0` and `∑ wᵢ ≤ w`;
* on a closed sub-ball `K = B̄(0, r)`, `r < R`, `Φ|_K` is a closed embedding, so each point
  `v ∈ K` has an open `W_v ∋ Φ v` with `Φ⁻¹(W_v) ∩ K` inside the local ball at `v`; a finite
  subcover of the compact `Φ(K)` and a partition of unity `θᵢ` subordinate to it split
  `∫_K w(Φ) J_Φ = ∑ᵢ ∫_K (θᵢ w)(Φ) J_Φ`, each term is bounded by the child with weight `θᵢ w`,
  and superadditivity sums the bounds;
* `B(0, R)` is the increasing union of the closed balls `B̄(0, R - 1/(m+1))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

/-- **Child: the local chart coarea inequality.** Bamler III, proof of `Prop_Slicing`, lines
6942–6975. Hypotheses as in `SplitFiberChartCoareaStatementGen`; the conclusion is that every
`v₀ ∈ B(0, R)` has a ball `B(v₀, ε) ⊆ B(0, R)` on which, for every continuous `w ≥ 0`,
`∫_{B(v₀,ε)} w(Φ v) J_Φ(v) dv ≤ liminf_{ρ → 0+} (2ρ)^{-k} ∫_{U ∩ {|y - a|_∞ < ρ}} w |ω_k| dg`.

Why true: `y(t, ·)` is a submersion at `Φ v₀` (regular fiber), so in a chart at `Φ v₀` the
inverse function theorem for `x ↦ (y(x), K x)`, with `K` a linear complement of `ker dy`,
gives a smooth local inverse `e⁻¹(b, p)` with `y(e⁻¹(b, p)) = b`. Put
`Ψ(v, b) = e⁻¹(b, K(Φ v))`: then `Ψ(v, a) = Φ v`, `y(Ψ(v, b)) = b`, and `Ψ` is a smooth
injective local diffeomorphism on `B̄(v₀, 2ε) × {|b - a|_∞ ≤ ρ₀}` for small `ε, ρ₀`. Since `Φ`
maps `B̄(v₀, ε)` into the open `U`, `Ψ(B(v₀, ε) × {|b - a|_∞ < ρ}) ⊆ U ∩ {|y - a|_∞ < ρ}` for
small `ρ`. By the change of variables for `Ψ` and the Gram identity
`|ω_k|(Ψ) · Jac Ψ = J_{Ψ(·, b)}` (as `dy ∘ dΨ = (0 | Id)`), followed by Fubini,
`(2ρ)^{-k} ∫_{Ψ(…)} w |ω_k| dg = (2ρ)^{-k} ∫_{|b - a|_∞ < ρ} ∫_{B(v₀,ε)} w(Ψ) J_{Ψ(·,b)} dv db`,
and the inner integral is continuous in `b` (uniform continuity on a compact set), with value
`∫_{B(v₀,ε)} w(Φ) J_Φ` at `b = a`. So the cube averages converge to the left side.

Size: 700–1100 lines (the parametrized inverse function theorem in a chart, the
change-of-variables formula for `Ψ` through the model change `E ≃ ℝⁿ`, the `k`-form Gram
identity, Fubini over `B(v₀, ε) × cube`, and the cube-average limit). -/
def SplitFiberChartCoareaLocalStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (t : ℝ)
    (a : Fin (n - 2) → ℝ),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t)) →
    RegularSplitFiber X y t a →
    ∀ U : Set X.data.M, IsOpen U →
    ∀ (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (R : ℝ),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (Metric.ball 0 R) →
      InjOn Φ (Metric.ball 0 R) → MapsTo Φ (Metric.ball 0 R) (splitFiber y t a ∩ U) →
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v)) →
      ∀ v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ ε > 0,
        Metric.ball v₀ ε ⊆ Metric.ball 0 R ∧
        ∀ w : X.data.M → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
          ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal
            (w (Φ v) * Real.sqrt (Matrix.of fun i j : Fin 2 =>
              (X.data.S.base.metric t).inner (Φ v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
                (EuclideanSpace.single j 1))).det) ≤
            Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ (n - 2))⁻¹) *
              ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ},
                ENNReal.ofReal (w x * splitPrefixJacobianGen X y (Fin.last (n - 2)) t x)
                ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric t))
              (𝓝[>] 0)

/-! ## Superadditivity of the right side -/

/-- `liminf` is superadditive in `ℝ≥0∞`. -/
private theorem chartCoarea_liminf_add_le {α : Type*} {F : Filter α} (u v : α → ℝ≥0∞) :
    liminf u F + liminf v F ≤ liminf (fun x => u x + v x) F := by
  simp only [liminf_eq_iSup_iInf]
  refine ENNReal.biSup_add_biSup_le' ⟨univ, univ_mem⟩ ⟨univ, univ_mem⟩ fun s hs s' hs' => ?_
  refine le_iSup₂_of_le (s ∩ s') (inter_mem hs hs') ?_
  exact le_iInf₂ fun x hx => add_le_add (iInf₂_le x hx.1) (iInf₂_le x hx.2)

/-- A finite sum of `liminf`s is at most the `liminf` of the sum. -/
private theorem chartCoarea_sum_liminf_le {α ι : Type*} {F : Filter α} (s : Finset ι)
    (U : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, liminf (U i) F ≤ liminf (fun x => ∑ i ∈ s, U i x) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    calc liminf (U i) F + ∑ j ∈ s, liminf (U j) F
        ≤ liminf (U i) F + liminf (fun x => ∑ j ∈ s, U j x) F := by gcongr
      _ ≤ liminf (fun x => U i x + ∑ j ∈ s, U j x) F := chartCoarea_liminf_add_le _ _
      _ = liminf (fun x => ∑ j ∈ insert i s, U j x) F := by
        simp_rw [Finset.sum_insert hi]

/-- A finite sum of lower integrals is at most the lower integral of the sum. -/
private theorem chartCoarea_sum_lintegral_le {β ι : Type*} [MeasurableSpace β] (μ : Measure β)
    (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    calc ∫⁻ x, f i x ∂μ + ∑ j ∈ s, ∫⁻ x, f j x ∂μ
        ≤ ∫⁻ x, f i x ∂μ + ∫⁻ x, ∑ j ∈ s, f j x ∂μ := by gcongr
      _ ≤ ∫⁻ x, f i x + ∑ j ∈ s, f j x ∂μ := le_lintegral_add _ _
      _ = ∫⁻ x, ∑ j ∈ insert i s, f j x ∂μ := by simp_rw [Finset.sum_insert hi]

/-- Superadditivity of the weighted tube `liminf` in the weight. -/
private theorem chartCoarea_tube_superadditive {α β : Type*} {F : Filter α}
    [MeasurableSpace β] (μ : Measure β) (c : α → ℝ≥0∞) (S : α → Set β) (om : β → ℝ)
    (hom : ∀ x, 0 ≤ om x) (ι : Type) (s : Finset ι) (u : ι → β → ℝ) (w : β → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hw : ∀ x, ∑ i ∈ s, u i x ≤ w x) :
    ∑ i ∈ s, liminf (fun ρ => c ρ * ∫⁻ x in S ρ, ENNReal.ofReal (u i x * om x) ∂μ) F ≤
      liminf (fun ρ => c ρ * ∫⁻ x in S ρ, ENNReal.ofReal (w x * om x) ∂μ) F := by
  refine (chartCoarea_sum_liminf_le s _).trans (liminf_le_liminf (Eventually.of_forall
    fun ρ => ?_))
  rw [← Finset.mul_sum]
  gcongr
  refine (chartCoarea_sum_lintegral_le _ s _).trans (lintegral_mono fun x => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hu i x) (hom x), ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw x) (hom x))

/-! ## Continuity of the area density -/

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] in
/-- The area density `√det(⟨∂_iΦ, ∂_jΦ⟩)` of a smooth map of an open plane set is continuous
there. -/
private theorem chartCoarea_continuousOn_gram {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {Φ : EuclideanSpace ℝ (Fin 2) → M} {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s)
    (hΦ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ s) :
    ContinuousOn (fun v => Real.sqrt (Matrix.of fun i j : Fin 2 => g.inner (Φ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v
        (EuclideanSpace.single j 1))).det) s := by
  have hT := hΦ.continuousOn_tangentMapWithin (by simp) hs.uniqueMDiffOn
  have hv : ∀ i : Fin 2, ContinuousOn (fun v => (⟨Φ v,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1)⟩ :
        TangentBundle 𝓘(ℝ, E) M)) s := by
    intro i
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 2) =>
        (⟨v, EuclideanSpace.single i 1⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (hT.comp hc.continuousOn fun v hv => hv).congr fun v hv => ?_
    change _ = (⟨Φ v, mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ s v
      (EuclideanSpace.single i 1)⟩ : TangentBundle 𝓘(ℝ, E) M)
    rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hv)]
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hentry : ∀ i j : Fin 2, ContinuousOn (fun v => g.inner (Φ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single j 1))) s :=
    fun i j => (hv i).inner_bundle (hv j)
  have hM : ContinuousOn (fun v => Matrix.of fun i j : Fin 2 => g.inner (Φ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v (EuclideanSpace.single j 1))) s :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hentry i j
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hM)

/-! ## The assembly -/

/-- `B(0, R)` is the increasing union of the closed balls `B̄(0, R - 1/(m+1))`. -/
private theorem chartCoarea_ball_eq_iUnion (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R =
      ⋃ m : ℕ, Metric.closedBall 0 (R - 1 / ((m : ℝ) + 1)) := by
  ext v
  simp only [Metric.mem_ball, Metric.mem_closedBall, mem_iUnion]
  constructor
  · intro hv
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hv)
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- **The cover and exhaustion assembly.** A continuous injective `Φ` on `B(0, R)` with a
continuous density `J ≥ 0`, a superadditive functional `L` of the weight, and the local
bound `∫_{B(v₀, ε)} w(Φ) J ≤ L(w)` at every point give `∫_{B(0,R)} w(Φ) J ≤ L(w)`. -/
private theorem chartCoarea_assembly {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] {Φ : EuclideanSpace ℝ (Fin 2) → M} {J : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : ℝ} (hΦ : ContinuousOn Φ (Metric.ball 0 R)) (hinj : InjOn Φ (Metric.ball 0 R))
    (hJ : ContinuousOn J (Metric.ball 0 R)) (hJ0 : ∀ v, 0 ≤ J v) (L : (M → ℝ) → ℝ≥0∞)
    (hL : ∀ (ι : Type) (s : Finset ι) (u : ι → M → ℝ) (w : M → ℝ), (∀ i x, 0 ≤ u i x) →
      (∀ x, ∑ i ∈ s, u i x ≤ w x) → ∑ i ∈ s, L (u i) ≤ L w)
    (hloc : ∀ v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ ε > 0,
      Metric.ball v₀ ε ⊆ Metric.ball 0 R ∧ ∀ w : M → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
        ∫⁻ v in Metric.ball v₀ ε, ENNReal.ofReal (w (Φ v) * J v) ≤ L w)
    (w : M → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) :
    ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ENNReal.ofReal (w (Φ v) * J v) ≤
      L w := by
  choose! ε hε hεR hεL using hloc
  have hK : ∀ r < R, ∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      ENNReal.ofReal (w (Φ v) * J v) ≤ L w := by
    intro r hr
    set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r with hKdef
    have hKR : K ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hr
    have hKc : IsCompact K := isCompact_closedBall 0 r
    have hΦK : ContinuousOn Φ K := hΦ.mono hKR
    let W : EuclideanSpace ℝ (Fin 2) → Set M := fun v => (Φ '' (K \ Metric.ball v (ε v)))ᶜ
    have hWo : ∀ v, IsOpen (W v) := fun v =>
      ((hKc.diff Metric.isOpen_ball).image_of_continuousOn
        (hΦK.mono sdiff_subset)).isClosed.isOpen_compl
    have hWv : ∀ v ∈ K, Φ v ∈ W v := by
      rintro v hv ⟨v', ⟨hv'K, hv'b⟩, he⟩
      have hvv : v' = v := hinj (hKR hv'K) (hKR hv) he
      rw [hvv] at hv'b
      exact hv'b (Metric.mem_ball_self (hε v (hKR hv)))
    have hWK : ∀ v v', v' ∈ K → Φ v' ∈ W v → v' ∈ Metric.ball v (ε v) := by
      intro v v' hv' hW
      by_contra h
      exact hW ⟨v', ⟨hv', h⟩, rfl⟩
    have hΦKc : IsCompact (Φ '' K) := hKc.image_of_continuousOn hΦK
    obtain ⟨t, ht⟩ := hΦKc.elim_finite_subcover (fun v : K => W v) (fun v => hWo v) (by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_iUnion.2 ⟨⟨v, hv⟩, hWv v hv⟩)
    obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate hΦKc.isClosed
      (fun i : t => W i.1.1) (fun i => hWo _) (by
        intro x hx
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)
    have hsum : ∀ x ∈ Φ '' K, ∑ i : t, f i x = 1 := fun x hx => by
      rw [← finsum_eq_sum_of_fintype]
      exact f.sum_eq_one hx
    have hsle : ∀ x, ∑ i : t, f i x ≤ 1 := fun x => by
      rw [← finsum_eq_sum_of_fintype]
      exact f.sum_le_one x
    have hnn : ∀ (i : t) v, 0 ≤ f i (Φ v) * w (Φ v) * J v := fun i v =>
      mul_nonneg (mul_nonneg (f.nonneg i _) (hw0 _)) (hJ0 v)
    have hpt : EqOn (fun v => ENNReal.ofReal (w (Φ v) * J v))
        (fun v => ∑ i : t, ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)) K := by
      intro v hv
      simp only
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i v, ← Finset.sum_mul, ← Finset.sum_mul,
        hsum _ (mem_image_of_mem Φ hv), one_mul]
    have hpiece : ∀ i : t, ∫⁻ v in K, ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v) ≤
        L (fun x => f i x * w x) := by
      intro i
      set v₀ := i.1.1
      have hv₀ : v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hKR i.1.2
      have hzero : EqOn (fun v => ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v))
          ((Metric.ball v₀ (ε v₀)).indicator
            fun v => ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)) K := by
        intro v hv
        by_cases hb : v ∈ Metric.ball v₀ (ε v₀)
        · simp only [indicator_of_mem hb]
        · rw [indicator_of_notMem hb]
          have hW : Φ v ∉ W v₀ := fun hW => hb (hWK v₀ v hv hW)
          have h0 : f i (Φ v) = 0 := image_eq_zero_of_notMem_tsupport fun h => hW (hf i h)
          simp only [h0, zero_mul, ENNReal.ofReal_zero]
      calc ∫⁻ v in K, ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)
          = ∫⁻ v in K, (Metric.ball v₀ (ε v₀)).indicator
              (fun v => ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)) v :=
            setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hzero
        _ ≤ ∫⁻ v, (Metric.ball v₀ (ε v₀)).indicator
              (fun v => ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)) v :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ v in Metric.ball v₀ (ε v₀), ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v) :=
            lintegral_indicator Metric.isOpen_ball.measurableSet _
        _ ≤ L (fun x => f i x * w x) :=
            hεL v₀ hv₀ (fun x => f i x * w x) ((f i).continuous.mul hw)
              fun x => mul_nonneg (f.nonneg i x) (hw0 x)
    have hmeas : ∀ i ∈ (Finset.univ : Finset t), AEMeasurable
        (fun v => ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v)) (volume.restrict K) := by
      intro i _
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((((f i).continuous.comp_continuousOn hΦK).mul (hw.comp_continuousOn hΦK)).mul
          (hJ.mono hKR))).aemeasurable Metric.isClosed_closedBall.measurableSet
    calc ∫⁻ v in K, ENNReal.ofReal (w (Φ v) * J v)
        = ∫⁻ v in K, ∑ i : t, ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v) :=
          setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hpt
      _ = ∑ i : t, ∫⁻ v in K, ENNReal.ofReal (f i (Φ v) * w (Φ v) * J v) :=
          lintegral_finsetSum' _ hmeas
      _ ≤ ∑ i : t, L (fun x => f i x * w x) := Finset.sum_le_sum fun i _ => hpiece i
      _ ≤ L w := hL t Finset.univ (fun i x => f i x * w x) w
          (fun i x => mul_nonneg (f.nonneg i x) (hw0 x)) fun x => by
            rw [← Finset.sum_mul]
            calc (∑ i : t, f i x) * w x ≤ 1 * w x :=
                  mul_le_mul_of_nonneg_right (hsle x) (hw0 x)
              _ = w x := one_mul _
  rw [chartCoarea_ball_eq_iUnion R, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun m m' hmm' => Metric.closedBall_subset_closedBall (by
      have : ((m : ℝ) + 1) ≤ (m' : ℝ) + 1 := by gcongr
      have h1 : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) this
      linarith))]
  exact iSup_le fun m => hK _ (by
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith)

/-! ## The chart coarea inequality -/

/-- **The chart coarea inequality, over its local form.** -/
theorem splitFiberChartCoareaGen_of_local {n : ℕ}
    (hloc : SplitFiberChartCoareaLocalStatementGen.{u} E n) :
    SplitFiberChartCoareaStatementGen.{u} E n := by
  intro hn h2 X y t a hy hreg w hw hw0 U hU Φ R hΦ hinj hmaps himm
  exact chartCoarea_assembly (M := X.data.M) hΦ.continuousOn hinj
    (chartCoarea_continuousOn_gram (X.data.S.base.metric t) Metric.isOpen_ball hΦ)
    (fun v => Real.sqrt_nonneg _)
    (fun w' => Filter.liminf (fun ρ : ℝ => ENNReal.ofReal (((2 * ρ) ^ (n - 2))⁻¹) *
      ∫⁻ x in U ∩ {x | ∀ j, |y j t x - a j| < ρ},
        ENNReal.ofReal (w' x * splitPrefixJacobianGen X y (Fin.last (n - 2)) t x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric t)) (𝓝[>] 0))
    (chartCoarea_tube_superadditive _ _ _ _ fun x => Real.sqrt_nonneg _)
    (hloc hn h2 X y t a hy hreg U hU Φ R hΦ hinj hmaps himm) w hw hw0

end RicciFlow.Bamler.Structure
