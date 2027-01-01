/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities
import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap

/-! # The unit link of a static split limit is nonempty

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source line 5776): a nonempty static split
limit with `k ≤ 3`, the radial identities and compact shells has a point with
`q = 1` and `y = 0` (`rowUnitLink`, proving `RowUnitLinkStatement`).

Instead of following gradient flows, we use a connectedness argument for the map
`F = (q, y) : Limit → ℝ × ℝᵏ` on `U = {q > 0}`:

* `F` is a submersion on `U`: `dq(∇q) = 4q > 0`, `dyₐ(∇q) = 0` (radial identities),
  and `dy` is onto by the local splitting charts; hence `F '' U` is open;
* `F '' U` is relatively closed in `(0, ∞) × ℝᵏ` by the compactness of the shells;
* `U` is nonempty: if `q ≡ 0` the Hessian identity gives `g = Σ dyₐ²` on `ker dy ≠ 0`
  (since `k < 4`), contradicting positivity of the metric.

So `F '' U = (0, ∞) × ℝᵏ ∋ (1, 0)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The map `F = (q, y)` of the limit. -/
def radialCoordinateMap (L : SplitStaticLimit k X y t) (x : L.Limit) : ℝ × (Fin k → ℝ) :=
  (L.radialPotential x, fun a => L.coordinate a x)

/-- `F = (q, y)` is smooth. -/
theorem radialCoordinateMap_contMDiff (L : SplitStaticLimit k X y t) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) ∞ L.radialCoordinateMap :=
  L.radialPotential_contMDiff.prodMk_space
    (contMDiff_pi_space.mpr fun a => L.coordinate_smooth a)

/-- The components of `dF`. -/
theorem mfderiv_radialCoordinateMap_apply (L : SplitStaticLimit k X y t) (x : L.Limit)
    (w : TangentSpace (𝓡 4) x) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) L.radialCoordinateMap x w : ℝ × (Fin k → ℝ)) =
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential x w,
        fun a => mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) x w) := by
  have hF := (L.radialCoordinateMap_contMDiff x).mdifferentiableAt (by simp)
  have hcomp (ℓ : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ) :
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (ℓ ∘ L.radialCoordinateMap) x w =
        ℓ (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) L.radialCoordinateMap x w) := by
    rw [mfderiv_comp x ℓ.mdifferentiableAt hF, ℓ.mfderiv_eq]
    rfl
  refine Prod.ext ?_ (funext fun a => ?_)
  · exact (hcomp (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))).symm
  · exact (hcomp ((ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))).symm

/-- `F = (q, y)` is a submersion where `q > 0`. -/
theorem mfderiv_radialCoordinateMap_surjective (L : SplitStaticLimit k X y t)
    (hR : L.HasRadialIdentities) {x : L.Limit} (hx : 0 < L.radialPotential x) :
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) L.radialCoordinateMap x) := by
  obtain ⟨V, hV, ψ, hψ, -, -, ⟨z, hz, rfl⟩, -, hcoord, -, -⟩ := L.local_split x
  let D : (EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ψ z
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k))
      (𝓡 4) ψ z :=
    ((hψ z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
  let dq : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) L.radialPotential (ψ z)
  let dy : Fin k → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun a =>
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z)
  have hderiv (a : Fin k) (w : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) :
      dy a (D w) = w.2 a := by
    have hyd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (L.coordinate a) (ψ z) :=
      ((L.coordinate_smooth a) (ψ z)).mdifferentiableAt (by simp)
    let ℓ : (EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (4 - k))) (EuclideanSpace ℝ (Fin k)))
    have hev : (L.coordinate a ∘ ψ) =ᶠ[𝓝 z] ℓ :=
      Filter.eventually_of_mem (hV.mem_nhds hz) fun p hp => hcoord p hp a
    have hℓ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ)
        (L.coordinate a ∘ ψ) z = ℓ := by
      rw [hev.mfderiv_eq]
      exact ℓ.mfderiv_eq
    have hc := mfderiv_comp z hyd hψd
    rw [hℓ] at hc
    have := congrArg (fun T => T w) hc
    exact this.symm
  have hq := (L.radialPotential_contMDiff (ψ z)).mdifferentiableAt (by simp)
  let g0 : EuclideanSpace ℝ (Fin 4) := gradFun L.metric L.radialPotential (ψ z)
  have hq0 : dq g0 = 4 * L.radialPotential (ψ z) := by
    have h := inner_gradFun L.metric L.radialPotential (ψ z) g0
    rw [← (hR (ψ z)).2.2.1]
    exact h.symm
  have hy0 (a : Fin k) : dy a g0 = 0 := by
    have hw := ((L.coordinate_smooth a) (ψ z)).mdifferentiableAt (by simp)
    have h := (hR (ψ z)).2.2.2 a 1
    rw [L.normGradSqFun_add_const_mul (ψ z) hq hw 1, L.normGradSqFun_coordinate] at h
    have hi := inner_gradFun L.metric (L.coordinate a) (ψ z) g0
    rw [L.metric.symm] at hi
    change _ = dy a g0 at hi
    rw [← hi]
    linarith
  intro p
  let s : ℝ := (p : ℝ × (Fin k → ℝ)).1
  let v : Fin k → ℝ := (p : ℝ × (Fin k → ℝ)).2
  let w1 : EuclideanSpace ℝ (Fin 4) := D (0, WithLp.toLp 2 v)
  let c : ℝ := (s - dq w1) / (4 * L.radialPotential (ψ z))
  refine ⟨w1 + c • g0, ?_⟩
  refine (L.mfderiv_radialCoordinateMap_apply (ψ z) (w1 + c • g0)).trans
    (Prod.ext ?_ (funext fun a => ?_))
  · change dq (w1 + c • g0) = s
    rw [map_add, map_smul, hq0, smul_eq_mul]
    have h4 : 4 * L.radialPotential (ψ z) ≠ 0 := by positivity
    have hc : c * (4 * L.radialPotential (ψ z)) = s - dq w1 := div_mul_cancel₀ _ h4
    linarith
  · change dy a (w1 + c • g0) = v a
    rw [map_add, map_smul, hy0, smul_zero, add_zero, hderiv]

/-- `q` is positive somewhere on a nonempty limit with `k ≤ 3`: otherwise `q ≡ 0` and
the Hessian identity gives `g(w, w) = 0` for some `w ≠ 0` with `dy(w) = 0`. -/
theorem exists_radialPotential_pos (L : SplitStaticLimit k X y t) (hk : k ≤ 3)
    (hR : L.HasRadialIdentities) (x0 : L.Limit) : ∃ x, 0 < L.radialPotential x := by
  by_contra hneg
  push Not at hneg
  have hzero : L.radialPotential = (0 : ℝ) • fun _ : L.Limit => (1 : ℝ) := by
    funext x
    rw [zero_smul]
    exact le_antisymm (hneg x) (hR x).1
  let dy : Fin k → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun a =>
    mvfderiv (𝓡 4) (L.coordinate a) x0
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun a => (dy a).toLinearMap
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hker : LinearMap.ker T ≠ ⊥ := T.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨w, hwT, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hdy (a : Fin k) : dy a w = 0 :=
    congrFun (LinearMap.mem_ker.mp hwT) a
  have hH := congrArg (fun A => A (vec2 (I := 𝓡 4) (x := x0) w w)) (hR x0).2.1
  have hv (f : Fin 1 → Fin 2) : vec2 (I := 𝓡 4) (x := x0) w w ∘ f = fun _ => w := by
    funext i
    exact ite_self w
  have hd (a : Fin k) : dualToCotangent (I := 𝓡 4)
      (mvfderiv (𝓡 4) (L.coordinate a) x0).toLinearMap (fun _ => w) = 0 :=
    (dualToCotangent_apply _ w).trans (hdy a)
  have hL : hessTensorAt L.metric L.radialPotential x0 (vec2 w w) = 0 := by
    refine (hessTensorAt_apply L.metric L.radialPotential x0 w w).trans ?_
    rw [hzero, hessFun_smul, zero_smul]
    rfl
  rw [hL] at hH
  simp only [Tensor0SSpace.smul_apply, Tensor0SSpace.sub_apply,
    Tensor0SSpace.sum_apply, metricTensor0S_apply, Tensor0SSpace.product_apply, hv,
    differential1FormFun, hd, mul_zero, Finset.sum_const_zero, sub_zero] at hH
  have hpos := L.metric.pos x0 w hw0
  have h00 : vec2 (I := 𝓡 4) (x := x0) w w 0 = w := ite_self w
  have h01 : vec2 (I := 𝓡 4) (x := x0) w w 1 = w := ite_self w
  rw [h00, h01, smul_eq_mul] at hH
  linarith

/-- `F '' {q > 0}` is relatively closed in `(0, ∞) × ℝᵏ`: near a limit point `p` the
preimages lie in one compact shell. -/
theorem closure_image_inter_subset (L : SplitStaticLimit k X y t)
    (hshell : ∀ a b R : ℝ, 0 < a → IsCompact (L.shell a b R)) :
    closure (L.radialCoordinateMap '' {x | 0 < L.radialPotential x}) ∩
        (Ioi 0 ×ˢ univ) ⊆ L.radialCoordinateMap '' {x | 0 < L.radialPotential x} := by
  rintro p ⟨hpc, hp1, -⟩
  have hp1 : 0 < p.1 := hp1
  let K := L.shell (p.1 / 2) (2 * p.1) (‖p.2‖ + 1)
  have hK : IsCompact (L.radialCoordinateMap '' K) :=
    (hshell _ _ _ (by positivity)).image L.radialCoordinateMap_contMDiff.continuous
  let B : Set (ℝ × (Fin k → ℝ)) := Metric.ball p (min (p.1 / 2) 1)
  have hsub : B ∩ L.radialCoordinateMap '' {x | 0 < L.radialPotential x} ⊆
      L.radialCoordinateMap '' K := by
    rintro _ ⟨hB, x, -, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hd : dist (L.radialCoordinateMap x) p < min (p.1 / 2) 1 := hB
    rw [Prod.dist_eq] at hd
    have h1 : dist (L.radialPotential x) p.1 < p.1 / 2 :=
      lt_of_le_of_lt (le_max_left _ _) (hd.trans_le (min_le_left _ _))
    have h2 : dist (fun a => L.coordinate a x) p.2 < 1 :=
      lt_of_le_of_lt (le_max_right _ _) (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h1
    obtain ⟨h1a, h1b⟩ := h1
    refine ⟨⟨by linarith, by linarith⟩, fun a => ?_⟩
    have ha := (dist_le_pi_dist _ _ a).trans_lt h2
    rw [Real.dist_eq] at ha
    have hpa : |p.2 a| ≤ ‖p.2‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm p.2 a
    have := abs_sub_abs_le_abs_sub (L.coordinate a x) (p.2 a)
    linarith
  have hpB : p ∈ B := Metric.mem_ball_self (lt_min (by positivity) one_pos)
  have hpK : p ∈ L.radialCoordinateMap '' K := by
    rw [← hK.isClosed.closure_eq]
    exact closure_mono hsub (Metric.isOpen_ball.inter_closure ⟨hpB, hpc⟩)
  obtain ⟨x, -, hx⟩ := hpK
  refine ⟨x, ?_, hx⟩
  have h : L.radialPotential x = p.1 := congrArg Prod.fst hx
  change 0 < L.radialPotential x
  linarith

end SplitStaticLimit

/-- **The unit link** (`RowUnitLinkStatement`). A nonempty static split limit with
`k ≤ 3`, the radial identities and compact shells has a point with `q = 1` and
`y = 0`: `F = (q, y)` maps `{q > 0}` onto `(0, ∞) × ℝᵏ`. -/
theorem rowUnitLink {k : ℕ} : RowUnitLinkStatement.{u} E k := by
  rintro X y t L hk hR ⟨x0⟩ hshell
  let U : Set L.Limit := {x | 0 < L.radialPotential x}
  have hU : IsOpen U := isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  have hopen : IsOpen (L.radialCoordinateMap '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hmap := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
      ((L.radialCoordinateMap_contMDiff x).of_le (by simp))
      (L.mfderiv_radialCoordinateMap_surjective hR hx)
    rw [← hmap]
    exact image_mem_map (hU.mem_nhds hx)
  obtain ⟨x1, hx1⟩ := L.exists_radialPotential_pos hk hR x0
  have hS : IsPreconnected (Ioi (0 : ℝ) ×ˢ (univ : Set (Fin k → ℝ))) :=
    ((convex_Ioi 0).prod convex_univ).isPreconnected
  have hsub := hS.subset_of_closure_inter_subset hopen
    ⟨L.radialCoordinateMap x1, ⟨hx1, mem_univ _⟩, x1, hx1, rfl⟩
    (L.closure_image_inter_subset hshell)
  obtain ⟨x, -, hx⟩ := hsub (show ((1 : ℝ), (0 : Fin k → ℝ)) ∈ Ioi (0 : ℝ) ×ˢ univ from
    ⟨by norm_num, mem_univ _⟩)
  exact ⟨x, congrArg Prod.fst hx, fun a => congrFun (congrArg Prod.snd hx) a⟩

end RicciFlow.Bamler.Structure
