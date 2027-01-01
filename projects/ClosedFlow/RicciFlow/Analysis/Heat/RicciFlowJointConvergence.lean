/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Spatial convergence of Ricci flows gives joint smooth convergence

If coordinate Ricci flows `G_k(t, z)` (Gram matrices on an open set `U ⊆ ℝ × E`) converge to a
coordinate Ricci flow `G` in every spatial `C^r` norm, uniformly on compacta of `U` (so uniformly
in `t` on compact time ranges), then `G_k → G` in `C^∞` on compacta of `U` jointly in `(t, z)`.
The reason is the equation `∂ₜ G = -2 Ric(G)`: every mixed derivative `∂ₜʲ ∂_z^α G` is a fixed
smooth function of the spatial jet of `G` of order `|α| + 2j`.
This is the space-time step of Hamilton's compactness theorem and of Bamler II, Theorem 9.31.

## Main results

* `mapCInfConvergenceOnCompacts_of_derivativeTower`: the abstract bootstrap. A tower of
  maps `u i : V → X i` whose full derivatives are fixed smooth functions of the next level,
  `Du_i = D_i(u_{next i})`, and which converge uniformly on compacta at every level, converges
  in `C^∞` on compacta after composing with any smooth function.
* `mapCInfConvergenceOnCompacts_of_jetEvolution_spatial`: the same conclusion for solutions of
  any second-order evolution equation `∂ₜ G = Φ(j²_z G)` with `Φ` smooth on an open set of
  2-jets, from spatial convergence of all orders, uniform on compacta.
* `mapCInfConvergenceOnCompacts_of_ricciFlow_spatial`: the Ricci flow case, `Φ = jetRicciFlow b`
  on nondegenerate Gram matrices.

The spatial jets are `spatialJet G j q = D^j_z G(t, ·)(z)` for `q = (t, z)`; their tuples
`spatialJets G m q` form the tower. The time law `jetTimeLaw Φ j` expresses `∂ₜ` of the spatial
jet of order `j` through the spatial jet of order `j + 2`, by induction on `j` from the symmetry
of second derivatives.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.CheegerGromovCompactness

universe u

namespace RicciFlow.Analysis.Heat.JointConvergence

/-! ## The abstract derivative tower -/

section Tower

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `C^p` convergence on `K` only sees the functions on an open set containing `K`. -/
theorem mapCPConvergenceOn_congr_of_eqOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U K : Set V} (hU : IsOpen U) (hKU : K ⊆ U) {p : ℕ}
    {Φ Φ' : ℕ → V → Z} {Φinf Φinf' : V → Z}
    (h : MapCPConvergenceOn K p Φ Φinf) (hΦ : ∀ k, EqOn (Φ k) (Φ' k) U)
    (hΦinf : EqOn Φinf Φinf' U) : MapCPConvergenceOn K p Φ' Φinf' := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have heq : (fun y => Φ k y - Φinf y) =ᶠ[𝓝 x] (fun y => Φ' k y - Φinf' y) := by
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy
    rw [hΦ k hy, hΦinf hy]
  have h1 := hk0 k hk r hr x hx
  simp only [mapDerivNorm] at h1 ⊢
  rwa [← (heq.iteratedFDeriv ℝ r).eq_of_nhds]

/-- Uniform convergence on a compact set survives composition with a map that is continuous at
the limit values. -/
theorem tendstoUniformlyOn_comp_of_isCompact {α β γ : Type*} [TopologicalSpace α]
    [UniformSpace β] [UniformSpace γ] {f : ℕ → α → β} {g : α → β} {K : Set α}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hfg : TendstoUniformlyOn f g atTop K)
    {Fn : β → γ} (hFn : ∀ x ∈ K, ContinuousAt Fn (g x)) :
    TendstoUniformlyOn (fun k x => Fn (f k x)) (fun x => Fn (g x)) atTop K := by
  intro r hr
  have hU := (hK.image_of_continuousOn hg).uniformContinuousAt_of_continuousAt Fn
    (by rintro _ ⟨x, hx, rfl⟩; exact hFn x hx) hr
  filter_upwards [hfg _ hU] with k hk x hx
  exact hk x hx ⟨x, hx, rfl⟩

variable {X : ℕ → Type u} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

/-- **The derivative-tower bootstrap, order `p`.** See
`mapCInfConvergenceOnCompacts_of_derivativeTower`. -/
theorem mapCPConvergenceOn_of_derivativeTower
    (next : ℕ → ℕ) (π : ∀ i, X (next i) →L[ℝ] X i) (Ω : ∀ i, Set (X i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hπ : ∀ i, MapsTo (π i) (Ω (next i)) (Ω i))
    (D : ∀ i, X (next i) → (V →L[ℝ] X i)) (hD : ∀ i, ContDiffOn ℝ ∞ (D i) (Ω (next i)))
    {U : Set V} (hU : IsOpen U) (u : ℕ → ∀ i, V → X i) (uinf : ∀ i, V → X i)
    (huΩ : ∀ k i, ∀ q ∈ U, u k i q ∈ Ω i) (huinfΩ : ∀ i, ∀ q ∈ U, uinf i q ∈ Ω i)
    (hπu : ∀ k i, ∀ q ∈ U, π i (u k (next i) q) = u k i q)
    (hπuinf : ∀ i, ∀ q ∈ U, π i (uinf (next i) q) = uinf i q)
    (hDu : ∀ k i, ∀ q ∈ U, HasFDerivAt (u k i) (D i (u k (next i) q)) q)
    (hDuinf : ∀ i, ∀ q ∈ U, HasFDerivAt (uinf i) (D i (uinf (next i) q)) q)
    (hconv : ∀ i, ∀ K : Set V, IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun k => u k i) (uinf i) atTop K)
    (K : Set V) (hK : IsCompact K) (hKU : K ⊆ U) (p : ℕ) :
    ∀ (i : ℕ) (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Fn : X i → Z),
      ContDiffOn ℝ ∞ Fn (Ω i) →
      MapCPConvergenceOn K p (fun k q => Fn (u k i q)) (fun q => Fn (uinf i q)) := by
  have hC0 : ∀ (i : ℕ) (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Fn : X i → Z),
      ContDiffOn ℝ ∞ Fn (Ω i) →
      MapCPConvergenceOn K 0 (fun k q => Fn (u k i q)) (fun q => Fn (uinf i q)) := by
    intro i Z _ _ Fn hFn
    have hcont : ContinuousOn (uinf i) K := fun q hq =>
      (hDuinf i q (hKU hq)).continuousAt.continuousWithinAt
    have hFc : ∀ q ∈ K, ContinuousAt Fn (uinf i q) := fun q hq =>
      hFn.continuousOn.continuousAt ((hΩ i).mem_nhds (huinfΩ i q (hKU hq)))
    have htu := tendstoUniformlyOn_comp_of_isCompact hK hcont (hconv i K hK hKU) hFc
    rw [Metric.tendstoUniformlyOn_iff] at htu
    intro ε hε
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp (htu ε hε)
    refine ⟨k0, fun k hk r hr q hq => ?_⟩
    obtain rfl : r = 0 := by omega
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero]
    rw [← dist_eq_norm, dist_comm]
    exact (hk0 k hk q hq).le
  induction p with
  | zero => exact hC0
  | succ p ih =>
    intro i Z _ _ Fn hFn
    have hFd : ∀ y ∈ Ω i, DifferentiableAt ℝ Fn y := fun y hy =>
      (hFn.contDiffAt ((hΩ i).mem_nhds hy)).differentiableAt (by simp)
    let Ψ : X (next i) → (V →L[ℝ] Z) := fun y => (fderiv ℝ Fn (π i y)).comp (D i y)
    have hΨ : ContDiffOn ℝ ∞ Ψ (Ω (next i)) :=
      ((hFn.fderiv_of_isOpen (hΩ i) (by simp)).comp (π i).contDiff.contDiffOn
        (hπ i)).clm_comp (hD i)
    have hstep : ∀ (w : V → X i) (w' : V → X (next i)),
        (∀ q ∈ U, w q ∈ Ω i) → (∀ q ∈ U, π i (w' q) = w q) →
        (∀ q ∈ U, HasFDerivAt w (D i (w' q)) q) →
        EqOn (fun q => Ψ (w' q)) (fun q => fderiv ℝ (fun q => Fn (w q)) q) U := by
      intro w w' hwΩ hπw hDw q hq
      change Ψ (w' q) = fderiv ℝ (fun q => Fn (w q)) q
      have h := ((hFd _ (hwΩ q hq)).hasFDerivAt.comp q (hDw q hq)).fderiv
      simp only [Function.comp_def] at h
      rw [h]
      simp only [Ψ, hπw q hq]
    have hdiff : ∀ w : V → X i, (∀ q ∈ U, w q ∈ Ω i) →
        (∀ q ∈ U, DifferentiableAt ℝ w q) → DifferentiableOn ℝ (fun q => Fn (w q)) U :=
      fun w hwΩ hw q hq =>
        ((hFd _ (hwΩ q hq)).comp q (hw q hq)).differentiableWithinAt
    have hfd := mapCPConvergenceOn_congr_of_eqOn hU hKU (ih (next i) (V →L[ℝ] Z) Ψ hΨ)
      (fun k => hstep (u k i) (u k (next i)) (huΩ k i) (hπu k i) (hDu k i))
      (hstep (uinf i) (uinf (next i)) (huinfΩ i) (hπuinf i) (hDuinf i))
    exact MapCPConvergenceOn.succ_of_fderiv hU hKU (hC0 i Z Fn hFn) hfd
      (fun k => hdiff (u k i) (huΩ k i) fun q hq => (hDu k i q hq).differentiableAt)
      (hdiff (uinf i) (huinfΩ i) fun q hq => (hDuinf i q hq).differentiableAt)

/-- **The derivative-tower bootstrap.** Let `u k i, uinf i : V → X i` be levels of a tower with
projections `π i : X (next i) → X i` and a derivative law `Du_i(q) = D_i(u_{next i}(q))` on an
open set `U`, with `D i` smooth on open sets `Ω (next i)` containing the values. If every level
converges uniformly on compacta of `U`, then for every level `i` and every `Fn` smooth on `Ω i`,
`Fn ∘ u k i → Fn ∘ uinf i` in `C^∞` on compacta of `U`. -/
theorem mapCInfConvergenceOnCompacts_of_derivativeTower
    (next : ℕ → ℕ) (π : ∀ i, X (next i) →L[ℝ] X i) (Ω : ∀ i, Set (X i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hπ : ∀ i, MapsTo (π i) (Ω (next i)) (Ω i))
    (D : ∀ i, X (next i) → (V →L[ℝ] X i)) (hD : ∀ i, ContDiffOn ℝ ∞ (D i) (Ω (next i)))
    {U : Set V} (hU : IsOpen U) (u : ℕ → ∀ i, V → X i) (uinf : ∀ i, V → X i)
    (huΩ : ∀ k i, ∀ q ∈ U, u k i q ∈ Ω i) (huinfΩ : ∀ i, ∀ q ∈ U, uinf i q ∈ Ω i)
    (hπu : ∀ k i, ∀ q ∈ U, π i (u k (next i) q) = u k i q)
    (hπuinf : ∀ i, ∀ q ∈ U, π i (uinf (next i) q) = uinf i q)
    (hDu : ∀ k i, ∀ q ∈ U, HasFDerivAt (u k i) (D i (u k (next i) q)) q)
    (hDuinf : ∀ i, ∀ q ∈ U, HasFDerivAt (uinf i) (D i (uinf (next i) q)) q)
    (hconv : ∀ i, ∀ K : Set V, IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun k => u k i) (uinf i) atTop K)
    (i : ℕ) {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Fn : X i → Z)
    (hFn : ContDiffOn ℝ ∞ Fn (Ω i)) :
    MapCInfConvergenceOnCompacts U (fun k q => Fn (u k i q)) (fun q => Fn (uinf i q)) :=
  fun K hK hKU p => mapCPConvergenceOn_of_derivativeTower next π Ω hΩ hπ D hD hU u uinf huΩ
    huinfΩ hπu hπuinf hDu hDuinf hconv K hK hKU p i Z Fn hFn

end Tower

/-! ## Spatial jets -/

section Jets

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E F) in
/-- The space of spatial jets of order at most `m`: one continuous multilinear map of each
order `j ≤ m`. -/
abbrev SpatialJetSpace (m : ℕ) : Type u :=
  (j : Fin (m + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F

/-- The spatial iterated derivative of order `j` of `G` at `q = (t, z)`, that is
`D^j (G(t, ·))(z)`. -/
def spatialJet (G : ℝ × E → F) (j : ℕ) (q : ℝ × E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
  iteratedFDeriv ℝ j (fun z => G (q.1, z)) q.2

/-- The spatial jet of order at most `m` of `G` at `q`. -/
def spatialJets (G : ℝ × E → F) (m : ℕ) (q : ℝ × E) : SpatialJetSpace E F m :=
  fun j => spatialJet G j q

variable (E F) in
/-- Truncation of spatial jets to a lower order. -/
def jetProj {m m' : ℕ} (h : m ≤ m') :
    SpatialJetSpace E F m' →L[ℝ] SpatialJetSpace E F m :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE (by omega) j)

theorem jetProj_apply {m m' : ℕ} (h : m ≤ m') (x : SpatialJetSpace E F m') (j : Fin (m + 1)) :
    jetProj E F h x j = x (Fin.castLE (by omega) j) :=
  rfl

theorem jetProj_spatialJets (G : ℝ × E → F) {m m' : ℕ} (h : m ≤ m') (q : ℝ × E) :
    jetProj E F h (spatialJets G m' q) = spatialJets G m q :=
  rfl

theorem jetProj_jetProj {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'')
    (x : SpatialJetSpace E F m'') :
    jetProj E F h (jetProj E F h' x) = jetProj E F (h.trans h') x :=
  rfl

variable (E F) in
/-- The spatial derivative of a jet of order `m` read off the jet of order `m + 1`: the
component of order `j` is the left currying of the component of order `j + 1`. -/
def jetShift (m : ℕ) :
    SpatialJetSpace E F (m + 1) →L[ℝ] (E →L[ℝ] SpatialJetSpace E F m) :=
  (ContinuousLinearMap.piEquivL ℝ E (fun j : Fin (m + 1) =>
      ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F) :
      (∀ j : Fin (m + 1), E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F)
        →L[ℝ] (E →L[ℝ] SpatialJetSpace E F m)).comp
    (ContinuousLinearMap.pi fun j : Fin (m + 1) =>
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((j : ℕ) + 1) => E)
        F).toContinuousLinearEquiv :
          ContinuousMultilinearMap ℝ (fun _ : Fin ((j : ℕ) + 1) => E) F →L[ℝ]
            (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F)).comp
        (ContinuousLinearMap.proj j.succ))

theorem jetShift_apply (m : ℕ) (x : SpatialJetSpace E F (m + 1)) (v : E) (j : Fin (m + 1)) :
    jetShift E F m x v j =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((j : ℕ) + 1) => E) F (x j.succ) v :=
  rfl

variable (E F) in
/-- The order-two truncation of a spatial jet, read as a classical 2-jet
`(G, DG, D(DG))`. -/
def toJet2 : SpatialJetSpace E F 2 →L[ℝ] F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) :=
  (((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv :
      ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F →L[ℝ] F).comp
    (ContinuousLinearMap.proj (⟨0, by omega⟩ : Fin 3))).prod
  ((((continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv :
      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F →L[ℝ] (E →L[ℝ] F)).comp
    (ContinuousLinearMap.proj (⟨1, by omega⟩ : Fin 3))).prod
  ((ContinuousLinearMap.compL ℝ E (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F)
      (E →L[ℝ] F) ((continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv :
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F →L[ℝ] (E →L[ℝ] F))).comp
    ((((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F).toContinuousLinearEquiv :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F))).comp
      (ContinuousLinearMap.proj (⟨2, by omega⟩ : Fin 3)))))

/-- The order-two spatial jet is the classical 2-jet of the time slice. -/
theorem toJet2_spatialJets (G : ℝ × E → F) (q : ℝ × E) :
    toJet2 E F (spatialJets G 2 q) =
      DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · ext v
    simp [toJet2, spatialJets, spatialJet, DifferentialGeometry.Analysis.jet2]
  · ext v w
    simp [toJet2, spatialJets, spatialJet, DifferentialGeometry.Analysis.jet2,
      iteratedFDeriv_two_apply]

end Jets

/-! ## Calculus of spatial jets -/

section JetCalculus

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial jet of order `0` is the function itself. -/
theorem spatialJet_zero_eq (G : ℝ × E → F) :
    spatialJet G 0 = fun q => (continuousMultilinearCurryFin0 ℝ E F).symm (G q) :=
  rfl

/-- `D^{j+1}_z G` is the left currying of `D_z (D^j_z G)`, read through the full derivative of
`D^j_z G`. -/
theorem spatialJet_succ_eq {G : ℝ × E → F} {j : ℕ} {q : ℝ × E}
    (h : DifferentiableAt ℝ (spatialJet G j) q) :
    spatialJet G (j + 1) q =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
        ((fderiv ℝ (spatialJet G j) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have hc0 := HasFDerivAt.comp q.2 (f := fun z : E => (q.1, z)) (g := spatialJet G j)
    h.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hc : HasFDerivAt (fun z => spatialJet G j (q.1, z))
      ((fderiv ℝ (spatialJet G j) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) q.2 := hc0
  rw [← hc.fderiv]
  rfl

/-- The spatial jets of a function smooth on an open set are jointly smooth there. -/
theorem contDiffOn_spatialJet {G : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (j : ℕ) : ContDiffOn ℝ ∞ (spatialJet G j) U := by
  induction j with
  | zero =>
    rw [spatialJet_zero_eq]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
      F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F).contDiff.comp_contDiffOn hG
  | succ j ih =>
    have hd : ContDiffOn ℝ ∞ (fun q =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
          ((fderiv ℝ (spatialJet G j) q).comp (ContinuousLinearMap.inr ℝ ℝ E))) U :=
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
        |>.toContinuousLinearEquiv : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F)
          →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) F).contDiff.comp_contDiffOn
        ((ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp contDiffOn_const))
    refine hd.congr fun q hq => ?_
    exact spatialJet_succ_eq ((ih.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))

/-- **Spatial law, one order.** The spatial derivative of `D^j_z G` is read off `D^{j+1}_z G`. -/
theorem fderiv_spatialJet_inr {G : ℝ × E → F} {j : ℕ} {q : ℝ × E}
    (h : DifferentiableAt ℝ (spatialJet G j) q) (v : E) :
    fderiv ℝ (spatialJet G j) q ((0 : ℝ), v) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
        (spatialJet G (j + 1) q) v := by
  rw [spatialJet_succ_eq h, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **Spatial law.** The spatial derivative of the jet of order `m` is `jetShift` of the jet of
order `m + 1`. -/
theorem fderiv_spatialJets_inr {G : ℝ × E → F} {m : ℕ} {q : ℝ × E}
    (h : ∀ j : Fin (m + 1), DifferentiableAt ℝ (spatialJet G j) q) (v : E) :
    fderiv ℝ (spatialJets G m) q ((0 : ℝ), v) =
      jetShift E F m (spatialJets G (m + 1) q) v := by
  have hpi : fderiv ℝ (fun q (j : Fin (m + 1)) => spatialJet G j q) q =
      ContinuousLinearMap.pi fun j : Fin (m + 1) => fderiv ℝ (spatialJet G j) q :=
    fderiv_pi h
  change fderiv ℝ (fun q (j : Fin (m + 1)) => spatialJet G j q) q ((0 : ℝ), v) = _
  rw [hpi]
  funext j
  rw [ContinuousLinearMap.pi_apply, jetShift_apply]
  exact fderiv_spatialJet_inr (h j) v

variable (E F) in
/-- The set of spatial jets of order `m + 2` whose 2-jet lies in `Ω₀`. -/
def jetDomain (Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))) (m : ℕ) :
    Set (SpatialJetSpace E F (m + 2)) :=
  ((toJet2 E F).comp (jetProj E F (by omega : 2 ≤ m + 2))) ⁻¹' Ω₀

theorem isOpen_jetDomain {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (hΩ₀ : IsOpen Ω₀) (m : ℕ) : IsOpen (jetDomain E F Ω₀ m) :=
  hΩ₀.preimage (ContinuousLinearMap.continuous _)

theorem jetProj_mapsTo_jetDomain (Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)))
    {m m' : ℕ} (h : m + 2 ≤ m' + 2) :
    MapsTo (jetProj E F h) (jetDomain E F Ω₀ m') (jetDomain E F Ω₀ m) := by
  intro x hx
  simp only [jetDomain, mem_preimage, ContinuousLinearMap.comp_apply] at hx ⊢
  rwa [jetProj_jetProj]

theorem spatialJets_mem_jetDomain {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    {G : ℝ × E → F} {q : ℝ × E}
    (h : DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2 ∈ Ω₀) (m : ℕ) :
    spatialJets G (m + 2) q ∈ jetDomain E F Ω₀ m := by
  simp only [jetDomain, mem_preimage, ContinuousLinearMap.comp_apply, jetProj_spatialJets,
    toJet2_spatialJets]
  exact h

/-- **The time law of spatial jets** for `∂ₜ G = Φ(j²_z G)`: `∂ₜ D^j_z G` as a function of the
spatial jet of order `j + 2`, defined by `∂ₜ D^{j+1}_z G = D_z (∂ₜ D^j_z G)`. -/
def jetTimeLaw (Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F) :
    (j : ℕ) → SpatialJetSpace E F (j + 2) → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F
  | 0 => fun x => (continuousMultilinearCurryFin0 ℝ E F).symm (Φ (toJet2 E F x))
  | j + 1 => fun x => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
      ((fderiv ℝ (jetTimeLaw Φ j) (jetProj E F (by omega) x)).comp (jetShift E F (j + 2) x))

theorem contDiffOn_jetTimeLaw {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (hΩ₀ : IsOpen Ω₀) {Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω₀) (j : ℕ) :
    ContDiffOn ℝ ∞ (jetTimeLaw Φ j) (jetDomain E F Ω₀ j) := by
  induction j with
  | zero =>
    have h1 : ContDiffOn ℝ ∞ (fun x : SpatialJetSpace E F 2 => Φ (toJet2 E F x))
        (jetDomain E F Ω₀ 0) :=
      hΦ.comp (toJet2 E F).contDiff.contDiffOn (fun x hx => hx)
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
      F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F).contDiff.comp_contDiffOn h1
  | succ j ih =>
    have h1 : ContDiffOn ℝ ∞ (fun x : SpatialJetSpace E F (j + 1 + 2) =>
        (fderiv ℝ (jetTimeLaw Φ j) (jetProj E F (by omega) x)).comp (jetShift E F (j + 2) x))
        (jetDomain E F Ω₀ (j + 1)) :=
      ((ih.fderiv_of_isOpen (isOpen_jetDomain hΩ₀ j) (m := ∞) (by simp)).comp
        (jetProj E F _).contDiff.contDiffOn (jetProj_mapsTo_jetDomain Ω₀ _)).clm_comp
        (jetShift E F (j + 2)).contDiff.contDiffOn
    exact (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm
      |>.toContinuousLinearEquiv : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F)
        →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) F).contDiff.comp_contDiffOn h1)

/-- **The time law.** For a smooth solution of `∂ₜ G = Φ(j²_z G)` on an open set, the time
derivative of the spatial jet of order `j` is `jetTimeLaw Φ j` of the spatial jet of order
`j + 2`. -/
theorem fderiv_spatialJet_time {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (hΩ₀ : IsOpen Ω₀) {Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω₀) {U : Set (ℝ × E)} (hU : IsOpen U) {G : ℝ × E → F}
    (hG : ContDiffOn ℝ ∞ G U)
    (hGΩ : ∀ q ∈ U, DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2 ∈ Ω₀)
    (hev : ∀ q ∈ U, fderiv ℝ G q ((1 : ℝ), (0 : E)) =
      Φ (DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2)) (j : ℕ) :
    ∀ q ∈ U, fderiv ℝ (spatialJet G j) q ((1 : ℝ), (0 : E)) =
      jetTimeLaw Φ j (spatialJets G (j + 2) q) := by
  have hsd : ∀ (i : ℕ), ∀ q ∈ U, DifferentiableAt ℝ (spatialJet G i) q := fun i q hq =>
    ((contDiffOn_spatialJet hU hG i).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  induction j with
  | zero =>
    intro q hq
    have hGd : HasFDerivAt G (fderiv ℝ G q) q :=
      ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    let L0 : F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
    have e0 : spatialJet G 0 = ⇑L0 ∘ G := rfl
    rw [e0, (L0.hasFDerivAt.comp q hGd).fderiv, ContinuousLinearMap.comp_apply, hev q hq,
      ← toJet2_spatialJets]
    rfl
  | succ j ih =>
    intro q hq
    have hH2 : ContDiffAt ℝ ∞ (spatialJet G j) q :=
      (contDiffOn_spatialJet hU hG j).contDiffAt (hU.mem_nhds hq)
    have hAd : DifferentiableAt ℝ (fderiv ℝ (spatialJet G j)) q :=
      (hH2.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    -- the curried time derivative of the jet of order `j + 1`
    have hstep1 : ∀ v : E,
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
          (fderiv ℝ (spatialJet G (j + 1)) q ((1 : ℝ), (0 : E))) v =
        fderiv ℝ (fderiv ℝ (spatialJet G j)) q ((1 : ℝ), (0 : E)) ((0 : ℝ), v) := by
      intro v
      let Lv : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
        (ContinuousLinearMap.apply ℝ _ v).comp
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
            |>.toContinuousLinearEquiv) : _ →L[ℝ] _)
      let Mv : ((ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
        ContinuousLinearMap.apply ℝ _ ((0 : ℝ), v)
      have h1 : HasFDerivAt (fun q' => Lv (spatialJet G (j + 1) q'))
          (Lv.comp (fderiv ℝ (spatialJet G (j + 1)) q)) q :=
        Lv.hasFDerivAt.comp q (hsd (j + 1) q hq).hasFDerivAt
      have h2 : HasFDerivAt (fun q' => Mv (fderiv ℝ (spatialJet G j) q'))
          (Mv.comp (fderiv ℝ (fderiv ℝ (spatialJet G j)) q)) q :=
        Mv.hasFDerivAt.comp q hAd.hasFDerivAt
      have heq : (fun q' => Lv (spatialJet G (j + 1) q')) =ᶠ[𝓝 q]
          (fun q' => Mv (fderiv ℝ (spatialJet G j) q')) := by
        filter_upwards [hU.mem_nhds hq] with q' hq'
        simp only [Lv, Mv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
        exact (fderiv_spatialJet_inr (hsd j q' hq') v).symm
      have h3 := congrArg (fun L => L ((1 : ℝ), (0 : E)))
        (h1.unique (h2.congr_of_eventuallyEq heq))
      simpa only [Lv, Mv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h3
    -- symmetry of second derivatives and the time law of order `j`
    have hsym : IsSymmSndFDerivAt ℝ (spatialJet G j) q := hH2.isSymmSndFDerivAt (by simp)
    have hRd : DifferentiableAt ℝ (jetTimeLaw Φ j) (spatialJets G (j + 2) q) :=
      ((contDiffOn_jetTimeLaw hΩ₀ hΦ j).contDiffAt ((isOpen_jetDomain hΩ₀ j).mem_nhds
        (spatialJets_mem_jetDomain (hGΩ q hq) j))).differentiableAt (by simp)
    have hJd : DifferentiableAt ℝ (spatialJets G (j + 2)) q :=
      differentiableAt_pi.2 fun i => hsd i q hq
    have hstep2 : ∀ v : E,
        fderiv ℝ (fderiv ℝ (spatialJet G j)) q ((1 : ℝ), (0 : E)) ((0 : ℝ), v) =
        fderiv ℝ (jetTimeLaw Φ j) (spatialJets G (j + 2) q)
          (jetShift E F (j + 2) (spatialJets G (j + 2 + 1) q) v) := by
      intro v
      rw [hsym ((1 : ℝ), (0 : E)) ((0 : ℝ), v)]
      let N : ((ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
        ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : E))
      have h1 : HasFDerivAt (fun q' => N (fderiv ℝ (spatialJet G j) q'))
          (N.comp (fderiv ℝ (fderiv ℝ (spatialJet G j)) q)) q :=
        N.hasFDerivAt.comp q hAd.hasFDerivAt
      have h2 : HasFDerivAt (fun q' => jetTimeLaw Φ j (spatialJets G (j + 2) q'))
          ((fderiv ℝ (jetTimeLaw Φ j) (spatialJets G (j + 2) q)).comp
            (fderiv ℝ (spatialJets G (j + 2)) q)) q :=
        hRd.hasFDerivAt.comp q hJd.hasFDerivAt
      have heq : (fun q' => N (fderiv ℝ (spatialJet G j) q')) =ᶠ[𝓝 q]
          (fun q' => jetTimeLaw Φ j (spatialJets G (j + 2) q')) := by
        filter_upwards [hU.mem_nhds hq] with q' hq'
        exact ih q' hq'
      have h3 := congrArg (fun L => L ((0 : ℝ), v))
        (h1.unique (h2.congr_of_eventuallyEq heq))
      simp only [N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h3
      rw [h3, fderiv_spatialJets_inr (fun i => hsd i q hq) v]
    apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).injective
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hstep1 v, hstep2 v]
    simp only [jetTimeLaw, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
    rfl

/-- The time component of the tower derivative: the time laws of all orders `≤ m + 2`. -/
def jetTowerTime (Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F) (m : ℕ)
    (y : SpatialJetSpace E F (m + 2 + 2)) : SpatialJetSpace E F (m + 2) :=
  fun j => jetTimeLaw Φ j (jetProj E F (by have := j.isLt; omega) y)

/-- The full space-time derivative of the spatial jet of order `m + 2`, as a function of the
spatial jet of order `m + 4`. -/
def jetTowerDeriv (Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F) (m : ℕ)
    (y : SpatialJetSpace E F (m + 2 + 2)) : (ℝ × E) →L[ℝ] SpatialJetSpace E F (m + 2) :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (jetTowerTime Φ m y) +
    (jetShift E F (m + 2) (jetProj E F (by omega) y)).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem jetTowerDeriv_apply (Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F) (m : ℕ)
    (y : SpatialJetSpace E F (m + 2 + 2)) (a : ℝ) (v : E) :
    jetTowerDeriv Φ m y (a, v) =
      a • jetTowerTime Φ m y + jetShift E F (m + 2) (jetProj E F (by omega) y) v :=
  rfl

theorem contDiffOn_jetTowerDeriv {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (hΩ₀ : IsOpen Ω₀) {Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω₀) (m : ℕ) :
    ContDiffOn ℝ ∞ (jetTowerDeriv Φ m) (jetDomain E F Ω₀ (m + 2)) := by
  have hT : ContDiffOn ℝ ∞ (jetTowerTime Φ m) (jetDomain E F Ω₀ (m + 2)) := by
    refine contDiffOn_pi.2 fun j => ?_
    exact (contDiffOn_jetTimeLaw hΩ₀ hΦ j).comp (jetProj E F _).contDiff.contDiffOn
      (jetProj_mapsTo_jetDomain Ω₀ _)
  exact (contDiffOn_const.smulRight hT).add
    (((jetShift E F (m + 2)).contDiff.comp
      (jetProj E F _).contDiff).contDiffOn.clm_comp contDiffOn_const)

/-- **The tower derivative law** for the spatial jets of a solution. -/
theorem hasFDerivAt_spatialJets {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (hΩ₀ : IsOpen Ω₀) {Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω₀) {U : Set (ℝ × E)} (hU : IsOpen U) {G : ℝ × E → F}
    (hG : ContDiffOn ℝ ∞ G U)
    (hGΩ : ∀ q ∈ U, DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2 ∈ Ω₀)
    (hev : ∀ q ∈ U, fderiv ℝ G q ((1 : ℝ), (0 : E)) =
      Φ (DifferentialGeometry.Analysis.jet2 (fun z => G (q.1, z)) q.2)) (m : ℕ)
    {q : ℝ × E} (hq : q ∈ U) :
    HasFDerivAt (spatialJets G (m + 2)) (jetTowerDeriv Φ m (spatialJets G (m + 2 + 2) q)) q := by
  rw [hasFDerivAt_pi']
  intro j
  have hd : DifferentiableAt ℝ (spatialJet G j) q :=
    ((contDiffOn_spatialJet hU hG j).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (m + 2 + 1) =>
      ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F) j).comp
        (jetTowerDeriv Φ m (spatialJets G (m + 2 + 2) q)) = fderiv ℝ (spatialJet G j) q := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, v⟩ := w
    have hsplit : fderiv ℝ (spatialJet G j) q (a, v) =
        a • fderiv ℝ (spatialJet G j) q ((1 : ℝ), (0 : E)) +
          fderiv ℝ (spatialJet G j) q ((0 : ℝ), v) := by
      rw [← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hsplit, fderiv_spatialJet_time hΩ₀ hΦ hU hG hGΩ hev j q hq, fderiv_spatialJet_inr hd v]
    rfl
  have h := hd.hasFDerivAt
  rw [← heq] at h
  exact h

/-- The time derivative read from a joint derivative. -/
theorem fderiv_apply_time_eq {G : ℝ × E → F} {q : ℝ × E} (hd : DifferentiableAt ℝ G q)
    {c : F} (h : HasDerivAt (fun s => G (s, q.2)) c q.1) :
    fderiv ℝ G q ((1 : ℝ), (0 : E)) = c := by
  have h2 : HasDerivAt (fun s => G (s, q.2)) (fderiv ℝ G q ((1 : ℝ), (0 : E))) q.1 :=
    hd.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h2.unique h

end JetCalculus

/-! ## Joint convergence of solutions -/

section Convergence

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Joint smooth convergence for a second-order evolution equation.** Let `G k, Ginf` be
smooth on an open set `U ⊆ ℝ × E`, with spatial 2-jets in an open set `Ω₀` on which `Φ` is
smooth, and solve `∂ₜ G = Φ(j²_z G)` on `U`. If for every order `r` the spatial derivatives
`D^r_z G k` converge to `D^r_z Ginf` uniformly on compacta of `U`, then `G k → Ginf` in `C^∞`
on compacta of `U`, jointly in `(t, z)`. -/
theorem mapCInfConvergenceOnCompacts_of_jetEvolution_spatial
    {Ω₀ : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))} (hΩ₀ : IsOpen Ω₀)
    {Φ : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F} (hΦ : ContDiffOn ℝ ∞ Φ Ω₀)
    {U : Set (ℝ × E)} (hU : IsOpen U) (G : ℕ → ℝ × E → F) (Ginf : ℝ × E → F)
    (hG : ∀ k, ContDiffOn ℝ ∞ (G k) U) (hGinf : ContDiffOn ℝ ∞ Ginf U)
    (hGΩ : ∀ k, ∀ q ∈ U, DifferentialGeometry.Analysis.jet2 (fun z => G k (q.1, z)) q.2 ∈ Ω₀)
    (hGinfΩ : ∀ q ∈ U, DifferentialGeometry.Analysis.jet2 (fun z => Ginf (q.1, z)) q.2 ∈ Ω₀)
    (hev : ∀ k, ∀ q ∈ U, HasDerivAt (fun s => G k (s, q.2))
      (Φ (DifferentialGeometry.Analysis.jet2 (fun z => G k (q.1, z)) q.2)) q.1)
    (hevinf : ∀ q ∈ U, HasDerivAt (fun s => Ginf (s, q.2))
      (Φ (DifferentialGeometry.Analysis.jet2 (fun z => Ginf (q.1, z)) q.2)) q.1)
    (hconv : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U → ∀ r : ℕ,
      TendstoUniformlyOn (fun k q => iteratedFDeriv ℝ r (fun z => G k (q.1, z)) q.2)
        (fun q => iteratedFDeriv ℝ r (fun z => Ginf (q.1, z)) q.2) atTop K) :
    MapCInfConvergenceOnCompacts U G Ginf := by
  have hev' : ∀ k, ∀ q ∈ U, fderiv ℝ (G k) q ((1 : ℝ), (0 : E)) =
      Φ (DifferentialGeometry.Analysis.jet2 (fun z => G k (q.1, z)) q.2) := fun k q hq =>
    fderiv_apply_time_eq (((hG k).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hev k q hq)
  have hevinf' : ∀ q ∈ U, fderiv ℝ Ginf q ((1 : ℝ), (0 : E)) =
      Φ (DifferentialGeometry.Analysis.jet2 (fun z => Ginf (q.1, z)) q.2) := fun q hq =>
    fderiv_apply_time_eq ((hGinf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hevinf q hq)
  let L : SpatialJetSpace E F (0 + 2) →L[ℝ] F :=
    ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv :
      ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F →L[ℝ] F).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (0 + 2 + 1) =>
          ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => E) F) ⟨0, by omega⟩)
  have hFn : ContDiffOn ℝ ∞ ⇑L (jetDomain E F Ω₀ 0) := L.contDiff.contDiffOn
  have key := mapCInfConvergenceOnCompacts_of_derivativeTower (V := ℝ × E)
    (X := fun i => SpatialJetSpace E F (i + 2)) (fun i => i + 2)
    (fun i => jetProj E F (by omega)) (fun i => jetDomain E F Ω₀ i)
    (fun i => isOpen_jetDomain hΩ₀ i) (fun i => jetProj_mapsTo_jetDomain Ω₀ _)
    (fun i => jetTowerDeriv Φ i) (fun i => contDiffOn_jetTowerDeriv hΩ₀ hΦ i) hU
    (fun k i => spatialJets (G k) (i + 2)) (fun i => spatialJets Ginf (i + 2))
    (fun k i q hq => spatialJets_mem_jetDomain (hGΩ k q hq) i)
    (fun i q hq => spatialJets_mem_jetDomain (hGinfΩ q hq) i)
    (fun k i q hq => rfl) (fun i q hq => rfl)
    (fun k i q hq => hasFDerivAt_spatialJets hΩ₀ hΦ hU (hG k) (hGΩ k) (hev' k) i hq)
    (fun i q hq => hasFDerivAt_spatialJets hΩ₀ hΦ hU hGinf hGinfΩ hevinf' i hq)
    (fun i K hK hKU => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h := fun j : Fin (i + 2 + 1) =>
        Metric.tendstoUniformlyOn_iff.mp (hconv K hK hKU j) ε hε
      filter_upwards [Filter.eventually_all.2 h] with k hk q hq
      exact (dist_pi_lt_iff hε).2 fun j => hk j q hq)
    0 L hFn
  have e1 : (fun k q => L (spatialJets (G k) (0 + 2) q)) = G :=
    funext fun k => funext fun q => rfl
  have e2 : (fun q => L (spatialJets Ginf (0 + 2) q)) = Ginf := funext fun q => rfl
  rw [e1, e2] at key
  exact key

open DifferentialGeometry.Analysis in
/-- **Spatial convergence of coordinate Ricci flows gives joint `C^∞` convergence.** Let
`G k, Ginf : ℝ × E → (Fin n → Fin n → ℝ)` be Gram matrices, in the coordinate frame `b`,
smooth and nondegenerate on an open set `U ⊆ ℝ × E`, each solving the coordinate Ricci flow
equation `∂ₜ G = -2 Ric(G)` (`jetRicciFlow b`) on `U`. If for every order `r` the spatial
derivatives `D^r_z G k` converge to `D^r_z Ginf` uniformly on compacta of `U` (uniformly in `t`
on compact time ranges), then `G k → Ginf` in `C^∞` on compacta of `U`, jointly in `(t, z)`. -/
theorem mapCInfConvergenceOnCompacts_of_ricciFlow_spatial {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Fin n → E) {U : Set (ℝ × E)} (hU : IsOpen U)
    (G : ℕ → ℝ × E → (Fin n → Fin n → ℝ)) (Ginf : ℝ × E → (Fin n → Fin n → ℝ))
    (hG : ∀ k, ContDiffOn ℝ ∞ (G k) U) (hGinf : ContDiffOn ℝ ∞ Ginf U)
    (hdet : ∀ k, ∀ q ∈ U, (Matrix.of (G k q)).det ≠ 0)
    (hdetinf : ∀ q ∈ U, (Matrix.of (Ginf q)).det ≠ 0)
    (hrf : ∀ k, ∀ q ∈ U, HasDerivAt (fun s => G k (s, q.2))
      (jetRicciFlow b (jet2 (fun z => G k (q.1, z)) q.2)) q.1)
    (hrfinf : ∀ q ∈ U, HasDerivAt (fun s => Ginf (s, q.2))
      (jetRicciFlow b (jet2 (fun z => Ginf (q.1, z)) q.2)) q.1)
    (hconv : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U → ∀ r : ℕ,
      TendstoUniformlyOn (fun k q => iteratedFDeriv ℝ r (fun z => G k (q.1, z)) q.2)
        (fun q => iteratedFDeriv ℝ r (fun z => Ginf (q.1, z)) q.2) atTop K) :
    MapCInfConvergenceOnCompacts U G Ginf := by
  let Ω₀ : Set (MatJet E n) := {p | (Matrix.of p.1).det ≠ 0}
  have hΩ₀ : IsOpen Ω₀ :=
    isOpen_compl_singleton.preimage (Continuous.matrix_det (by exact continuous_fst))
  have hΦ : ContDiffOn ℝ ∞ (jetRicciFlow b) Ω₀ := fun p hp =>
    (contDiffAt_jetRicciFlow b hp).contDiffWithinAt
  exact mapCInfConvergenceOnCompacts_of_jetEvolution_spatial hΩ₀ hΦ hU G Ginf hG hGinf
    (fun k q hq => hdet k q hq) hdetinf hrf hrfinf hconv

end Convergence

end RicciFlow.Analysis.Heat.JointConvergence
