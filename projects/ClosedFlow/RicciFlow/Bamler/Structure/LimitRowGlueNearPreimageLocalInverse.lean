/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # Local `2`-Lipschitz inverses of maps with `f^* h ≥ g / 4`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1): the generic inverse-function step behind the near same-time
preimages of the local maps of an atlas (`LimitRowGlueNearPreimageLocalStatement`).

* `mfderiv_partialDiffeomorph_symm_right_inv`: `dΦ ∘ dΦ⁻¹ = id` on the target.
* `exists_nhds_lipschitz_localInverse`: let `f : X → M` be smooth on an open `V` between
  manifolds of the same dimension, with `g ≤ 4 f^* h` on `V`. About `f p`, `p ∈ V`, there are an
  open `N` and a right inverse `G : N → V` of `f` with `d_g(G w₁, G w₂) ≤ 2 d_h(w₁, w₂)`.
  Proof: the inverse function theorem (`isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv`
  in `DifferentialGeometry.Topology.Manifold`) gives a partial diffeomorphism `Φ` with `f = Φ`
  near `p`; its inverse satisfies `(Φ⁻¹)^* g ≤ 4 h`, and on a small `h`-ball the distance
  comparison `edistOf_map_le_of_metric_upper_on_ball` (in
  `DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions`) applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 n) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- `dΦ_{Φ⁻¹ z} (dΦ⁻¹_z v) = v` for a point `z` of the target of a partial diffeomorphism. -/
theorem mfderiv_partialDiffeomorph_symm_right_inv
    (Φ : PartialDiffeomorph (𝓡 n) 𝓘(ℝ, E) X M ∞) {z : M} (hz : z ∈ Φ.target)
    (v : TangentSpace 𝓘(ℝ, E) z) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) Φ (Φ.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v) = v := by
  have hs : Φ.symm z ∈ Φ.source := Φ.map_target hz
  have hΦ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) Φ (Φ.symm z) := Φ.mdifferentiableAt (by simp) hs
  have hΦs : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) Φ.symm z :=
    Φ.symm.mdifferentiableAt (by simp) (show z ∈ Φ.symm.source from hz)
  have hcomp := mfderiv_comp z hΦ hΦs
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ ∘ Φ.symm) z = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id z := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [Φ.open_target.mem_nhds hz] with q hq
    exact Φ.right_inv hq
  have h := congrArg (fun T => T v) hcomp
  rw [hid, mfderiv_id] at h
  exact h.symm

variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Local `2`-Lipschitz right inverses.** See the module docstring. -/
theorem exists_nhds_lipschitz_localInverse (g' : SmoothRiemannianMetric (𝓡 n) X)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : n = Module.finrank ℝ E) {f : X → M}
    {V : Set X} (hV : IsOpen V) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ f V)
    (hb : ∀ y ∈ V, ∀ u : TangentSpace (𝓡 n) y, g'.inner y u u ≤
      4 * h.inner (f y) (mfderiv (𝓡 n) 𝓘(ℝ, E) f y u) (mfderiv (𝓡 n) 𝓘(ℝ, E) f y u))
    {p : X} (hp : p ∈ V) :
    ∃ N : Set M, IsOpen N ∧ f p ∈ N ∧ ∃ G : M → X, (∀ w ∈ N, G w ∈ V ∧ f (G w) = w) ∧
      ∀ w₁ ∈ N, ∀ w₂ ∈ N, riemannianEDistOf (I := 𝓡 n) g' (G w₁) (G w₂) ≤
        2 * riemannianEDistOf (I := 𝓘(ℝ, E)) h w₁ w₂ := by
  have hfa : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) f p :=
    (hf.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) f p
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun u hu => ?_
    by_contra hne
    have h1 : g'.inner p u u ≤ 4 * h.inner (f p) (D u) (D u) := hb p hp u
    have h2 := g'.pos p u hne
    have h3 : h.inner (f p) (D u) (D u) = 0 := by
      have h4 : (h.inner (f p)) (D u) = 0 := by
        rw [hu]
        exact map_zero _
      rw [h4]
      rfl
    rw [h3, mul_zero] at h1
    linarith
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    (D.toLinearMap.linearEquivOfInjective hinj hfr).toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, E) ∞ f p :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      f hf hV p hp A hfa.hasMFDerivAt
  obtain ⟨Φ, hpΦ, hfΦ⟩ := hloc
  have hpt : f p = Φ p := hfΦ hpΦ
  set Ω : Set M := Φ.target ∩ Φ.symm ⁻¹' V with hΩ
  have hΩo : IsOpen Ω := by
    have h1 := Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hV
    exact h1
  have hwΩ : f p ∈ Ω := by
    rw [hpt]
    refine ⟨Φ.map_source hpΦ, ?_⟩
    change Φ.toPartialEquiv.symm (Φ.toPartialEquiv p) ∈ V
    rw [Φ.left_inv hpΦ]
    exact hp
  have hfG : ∀ w ∈ Ω, f (Φ.symm w) = w := by
    intro w hw
    have h1 : f (Φ.symm w) = Φ (Φ.symm w) := hfΦ (Φ.map_target hw.1)
    rw [h1]
    exact Φ.right_inv hw.1
  have hup : ∀ z ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) z,
      g'.inner (Φ.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v) ≤ (2 : ℝ) ^ 2 * h.inner z v v := by
    intro z hz v
    have hyV : Φ.symm z ∈ V := hz.2
    have hys : Φ.symm z ∈ Φ.source := Φ.map_target hz.1
    have hev : f =ᶠ[𝓝 (Φ.symm z)] Φ := by
      filter_upwards [Φ.open_source.mem_nhds hys] with q hq using hfΦ hq
    have hder : mfderiv (𝓡 n) 𝓘(ℝ, E) f (Φ.symm z) =
        mfderiv (𝓡 n) 𝓘(ℝ, E) Φ (Φ.symm z) := hev.mfderiv_eq
    have h1 := hb (Φ.symm z) hyV (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v)
    have e1 : f (Φ.symm z) = z := hfG z hz
    have e2 : mfderiv (𝓡 n) 𝓘(ℝ, E) f (Φ.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v) = v := by
      rw [hder]
      exact mfderiv_partialDiffeomorph_symm_right_inv Φ hz.1 v
    let Q : M → E → ℝ := fun q w => h.inner q w w
    have e3 : Q (f (Φ.symm z))
        (mfderiv (𝓡 n) 𝓘(ℝ, E) f (Φ.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) Φ.symm z v)) = Q z v :=
      congr (congrArg Q e1) e2
    calc _ ≤ _ := h1
      _ = 4 * Q z v := congrArg (fun r => 4 * r) e3
      _ = (2 : ℝ) ^ 2 * h.inner z v v := by
          change 4 * h.inner z v v = (2 : ℝ) ^ 2 * h.inner z v v
          norm_num
  obtain ⟨r, hr, hsub⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      h (f p) (hΩo.mem_nhds hwΩ)
  have hNΩ : ∀ w ∈ interior (riemannianClosedBallOf h (f p) (r / 4)), w ∈ Ω := fun w hw =>
    hsub (riemannianClosedBallOf_mono h (f p) (by linarith) (interior_subset hw))
  refine ⟨interior (riemannianClosedBallOf h (f p) (r / 4)), isOpen_interior,
    DifferentialGeometry.Geometry.Metric.mem_interior_riemannianClosedBallOf h (f p)
      (by positivity), Φ.symm, fun w hw => ⟨(hNΩ w hw).2, hfG w (hNΩ w hw)⟩, ?_⟩
  intro w₁ hw₁ w₂ hw₂
  have hd₁ : riemannianEDistOf h (f p) w₁ ≤ ENNReal.ofReal (r / 4) :=
    (interior_subset hw₁ : w₁ ∈ riemannianClosedBallOf h (f p) (r / 4))
  have hd₂ : riemannianEDistOf h (f p) w₂ ≤ ENNReal.ofReal (r / 4) :=
    (interior_subset hw₂ : w₂ ∈ riemannianClosedBallOf h (f p) (r / 4))
  have hball : riemannianClosedBallOf h w₁ (3 * r / 4) ⊆ Ω := by
    intro q hq
    refine hsub ?_
    change riemannianEDistOf h (f p) q ≤ ENNReal.ofReal r
    calc riemannianEDistOf h (f p) q
        ≤ riemannianEDistOf h (f p) w₁ + riemannianEDistOf h w₁ q :=
          riemannianEDistOf_triangle h _ _ _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (3 * r / 4) := add_le_add hd₁ hq
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hlt : riemannianEDistOf h w₁ w₂ < ENNReal.ofReal (3 * r / 4) := by
    calc riemannianEDistOf h w₁ w₂
        ≤ riemannianEDistOf h w₁ (f p) + riemannianEDistOf h (f p) w₂ :=
          riemannianEDistOf_triangle h _ _ _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := by
          rw [riemannianEDistOf_comm h w₁ (f p)]
          exact add_le_add hd₁ hd₂
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ < ENNReal.ofReal (3 * r / 4) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hmain := KappaSolutions.edistOf_map_le_of_metric_upper_on_ball h g' Φ.symm w₁ w₂
      (R := 3 * r / 4) (L := 2) (by positivity) (by norm_num) (fun q hq => (hball hq).1)
      (fun z hz v => hup z (hball hz) v) hlt
  rw [show ENNReal.ofReal 2 = 2 by norm_num] at hmain
  exact hmain

end RicciFlow.Bamler.Structure
