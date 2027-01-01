/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import DifferentialGeometry.Geometry.Exponential.LocalDiffeomorphism
import DifferentialGeometry.Geometry.Exponential.Smoothness.Domain
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Bundle.PartialMfderiv.Regularity

/-! # First-order uniqueness of Killing fields

A geodesic ending at a zero of a Killing field with zero covariant derivative
can be varied by its initial velocity. Differentiating the conserved pairing
recovers the field at the other end. Short segments suffice for propagation.
-/

noncomputable section

open Bundle Filter Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open Geodesic Exponential CovariantDerivativeAlong AlongCurve
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.KillingGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {o : M}

local notation "VF" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

omit [BoundarylessManifold I M] in
private theorem along (g : SmoothRiemannianMetric I M) (K : VF) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    HasDerivAt (fun s => g.inner (γ s) (K (γ s)) (V s))
      (g.inner (γ t) (LeviCivita g K (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (V t) +
        g.inner (γ t) (K (γ t)) (covDerivAlong g γ V t)) t := by
  have hk := differentiableAt_chartRepAt_of_contMDiffAt_two (γ := γ)
    (V := fun s => K (γ s)) ((K.contMDiff.contMDiffAt.of_le (by simp)).comp t hγ)
  have h := Variation.inner_deriv_at (n := 2) (by norm_num) g γ
    (fun s => K (γ s)) V t hγ hk hV
  rw [covDerivAlong_eq_leviCivita_of_eventuallyEq g γ t (hγ.of_le (by norm_num))
    (K.mdifferentiable _) (Filter.EventuallyEq.refl _ _)] at h
  exact h

-- BEGIN READER conserved
theorem conserved {K : VF} (kill : lieDerivMetric g K = 0)
    {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (conn : IsPreconnected J)
    (smooth : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (geo : ∀ t ∈ J, HasGeodesicEquationAt g γ t) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    g.inner (γ a) (K (γ a)) (mfderiv 𝓘(ℝ, ℝ) I γ a (1 : ℝ)) =
      g.inner (γ b) (K (γ b)) (mfderiv 𝓘(ℝ, ℝ) I γ b (1 : ℝ)) := by
  let V := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  have h (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s => g.inner (γ s) (K (γ s)) (V s)) 0 t := by
    have d := along g K γ V t (smooth t ht)
      (differentiableAt_chartRepAt_curveVelocity (smooth t ht))
    have z : covDerivAlong g γ V t = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ t (smooth t ht) (geo t ht)
    have diag : lieDerivMetric g K (γ t) (V t) (V t) = 0 := by rw [kill]; rfl
    rw [cartan_formula_for_lie_deriv_metric, g.symm (γ t) (V t)] at diag
    have hz : g.inner (γ t) (LeviCivita g K (γ t) (V t)) (V t) = 0 := by linarith
    rw [z, map_zero, add_zero, show g.inner (γ t)
      (LeviCivita g K (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) (V t) = 0 from hz] at d
    exact d
  exact hJ.is_const_of_deriv_eq_zero conn
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) ha hb
-- END READER conserved

-- BEGIN READER radial_pairing
theorem radial_pairing {K : VF} (kill : lieDerivMetric g K = 0)
    (x : M) (v : TangentSpace I x) (hv : v ∈ expDomain g x) :
    let γ := fun t : ℝ => expMap g x (t • v)
    g.inner x (K x) v =
      g.inner (γ 1) (K (γ 1)) (mfderiv 𝓘(ℝ, ℝ) I γ 1 (1 : ℝ)) := by
  let γ := fun t : ℝ => expMap g x (t • v)
  have h1 : (1 : ℝ) • v ∈ expDomain g x := by rwa [one_smul]
  have h0 : (0 : ℝ) • v ∈ expDomain g x := by rw [zero_smul]; exact zero_mem_expDomain g x
  obtain ⟨η, J, hJ, hc, sub, hη, _⟩ := exists_isGeodesicOnWithInitial_eqOn_expMap h1
  have dom (t) (ht : t ∈ J) : t • v ∈ expDomain g x :=
    smul_mem_expDomain_iff.mpr ⟨η, J, hJ, hc, sub left_mem_uIcc, ht, hη⟩
  have sm (t) (ht : t ∈ J) : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t := by
    let w : E := v
    have q : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => s • w) :=
      contMDiff_id.smul contMDiff_const
    exact ((contMDiffAt_expMap g x (v := t • w) (dom t ht)).comp t q.contMDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have h := conserved kill hJ hc sm
    (fun t ht => hasGeodesicEquationAt_expMap_smul g x v (dom t ht))
    (sub left_mem_uIcc) (sub right_mem_uIcc)
  have init : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v := by
    let a : E := v
    have d := mfderiv_expMap_smul g x a 0 h0
    rw [zero_smul, mfderiv_expMap_at_zero] at d
    exact d
  rw [init] at h
  have z : γ 0 = x := by
    dsimp only [γ]
    rw [zero_smul]
    exact expMap_zero g x
  rw [z] at h
  exact h
-- END READER radial_pairing

omit [BoundarylessManifold I M] in
-- BEGIN READER endpoint_derivative
theorem endpoint_derivative {K : VF} {F : ℝ → ℝ → M}
    (smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry F) (0, 1))
    (value : K (F 0 1) = 0) (first : LeviCivita g K (F 0 1) = 0) :
    HasDerivAt (fun s => g.inner (F s 1) (K (F s 1))
      (mfderiv 𝓘(ℝ, ℝ) I (F s) 1 (1 : ℝ))) 0 0 := by
  let γ := fun s => F s 1
  let V := fun s => mfderiv 𝓘(ℝ, ℝ) I (F s) 1 (1 : ℝ)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    (smooth.comp (0 : ℝ) (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)
  have hv := ContMDiffAt.tangentMap_const_apply (f := F) (m := 2) (x := 0)
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (I' := I) 1 (1 : ℝ) smooth (by norm_num)
  have d := along g K γ V 0 hc (differentiableAt_chartRepAt_of_contMDiffAt_two hv)
  change K (γ 0) = 0 at value
  change LeviCivita g K (γ 0) = 0 at first
  rw [first, zero_apply, map_zero, zero_apply, value, map_zero, zero_apply, add_zero] at d
  exact d
-- END READER endpoint_derivative

-- BEGIN READER initial_zero
theorem initial_zero {K : VF} (kill : lieDerivMetric g K = 0)
    (x : M) (v : TangentSpace I x) (hv : v ∈ expDomain g x)
    (value : K (expMap g x v) = 0) (first : LeviCivita g K (expMap g x v) = 0) :
    K x = 0 := by
  let b : E := v
  let w : E := K x
  let u : ℝ → E := fun s => b + s • w
  let F := fun s t : ℝ => expMap g x (t • u s)
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u :=
    contMDiff_const.add (contMDiff_id.smul contMDiff_const)
  have atZero : u 0 = b := by simp [u]
  have hp : F 0 1 = expMap g x v := by
    dsimp only [F]
    rw [one_smul, atZero]
  have smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry F) (0, 1) := by
    let a := fun p : ℝ × ℝ => p.2 • u p.1
    have ha : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ a :=
      contMDiff_snd.smul (hu.comp contMDiff_fst)
    have hdom : a (0, 1) ∈ expDomain g x := by
      dsimp only [a]
      rw [one_smul, atZero]
      exact hv
    have hh := contMDiffAt_expMap g x (v := a (0, 1)) hdom
    exact hh.comp (0, 1) ha.contMDiffAt
  have d := endpoint_derivative (g := g) (K := K) smooth
    (by rw [hp]; exact value) (by rw [hp]; exact first)
  have hd : HasDerivAt (fun s => g.inner x (K x) (u s)) 0 0 := by
    apply d.congr_of_eventuallyEq
    have near : ∀ᶠ s in 𝓝 (0 : ℝ), u s ∈ expDomain g x :=
      hu.continuous.continuousAt.eventually
        ((isOpen_expDomain g x).eventually_mem (atZero.symm ▸ hv))
    filter_upwards [near] with s hs
    exact radial_pairing kill x (u s) hs
  have line : (fun s => g.inner x (K x) (u s)) =
      fun s : ℝ => g.inner x (K x) v + s * g.inner x (K x) (K x) := by
    funext s
    change g.inner x (K x) (v + s • K x) = _
    rw [map_add, map_smul, smul_eq_mul]
  rw [line] at hd
  have z := hd.unique ((hasDerivAt_mul_const (g.inner x (K x) (K x))).const_add _)
  exact Classical.byContradiction fun h => (g.pos x _ h).ne z
-- END READER initial_zero

omit [BoundarylessManifold I M] in
-- BEGIN READER reverse_segment
theorem reverse_segment (g : SmoothRiemannianMetric I M) (p : M)
    (u : TangentSpace I p) (hu : u ∈ expDomain g p) :
    ∃ v ∈ expDomain g (expMap g p u), expMap g (expMap g p u) v = p := by
  obtain ⟨γ, J, hJ, hc, h0, h1, hγ⟩ := hu
  have endpoint : expMap g p u = γ 1 := maximalGeodesic_eqOn g hJ hc h0 hγ h1
  obtain ⟨f, hf, init, geo⟩ := hγ
  rw [endpoint, ← hf 1]
  let r : ℝ ≃ₜ ℝ :=
    { toFun := fun t => -1 * t + 1
      invFun := fun t => -1 * t + 1
      left_inv := by intro t; ring
      right_inv := by intro t; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have start : r 0 = 1 := by change (-1 : ℝ) * 0 + 1 = 1; ring
  have finish : r 1 = 0 := by change (-1 : ℝ) * 1 + 1 = 0; ring
  have open' := hJ.preimage r.continuous
  have conn := r.isPreconnected_preimage.mpr hc
  have zero : (0 : ℝ) ∈ r ⁻¹' J := by rw [mem_preimage, start]; exact h1
  have one : (1 : ℝ) ∈ r ⁻¹' J := by rw [mem_preimage, finish]; exact h0
  let v := (-1 : ℝ) • (f 1).snd
  let η := fun t => (f (r t)).proj
  have rev : IsGeodesicOnWithInitial g η (r ⁻¹' J) (f 1).proj v := by
    refine ⟨fun s => ⟨(f (r s)).proj, (-1 : ℝ) • (f (r s)).snd⟩, fun _ => rfl, ?_,
      isMIntegralCurveOn_geodesicVectorField_comp_affine g geo (-1) 1⟩
    dsimp only
    rw [start]
  refine ⟨v, ⟨η, r ⁻¹' J, open', conn, zero, one, rev⟩, ?_⟩
  have e : expMap g (f 1).proj v = η 1 := maximalGeodesic_eqOn g open' conn zero rev one
  rw [e]
  dsimp only [η]
  rw [finish, init]
-- END READER reverse_segment

-- BEGIN READER local_zero
theorem local_zero {K : VF} (kill : lieDerivMetric g K = 0)
    (value : K o = 0) (first : LeviCivita g K o = 0) :
    ∀ᶠ y in 𝓝 o, K y = 0 := by
  obtain ⟨Φ, h0, exp⟩ := exists_open_nhds_expMap_diffeoOn g o
  let e := Φ.toOpenPartialHomeomorph
  have zero : e 0 = o := (exp 0 h0).trans (expMap_zero g o)
  have eq : (𝓝 (0 : E)).map e = 𝓝 o := (e.map_nhds_eq h0).trans (by rw [zero])
  rw [← eq, eventually_map]
  have small : ∀ᶠ u : E in 𝓝 0, (show TangentSpace I o from u) ∈ expDomain g o :=
    (isOpen_expDomain g o).eventually_mem (zero_mem_expDomain g o)
  filter_upwards [e.open_source.mem_nhds h0, small] with u hu hd
  have eU : e u = expMap g o u := exp u hu
  rw [eU]
  obtain ⟨v, hv, endpt⟩ := reverse_segment g o u hd
  exact initial_zero kill _ v hv (by rw [endpt]; exact value) (by rw [endpt]; exact first)
-- END READER local_zero

omit [I.Boundaryless] in
private theorem closed_data (g : SmoothRiemannianMetric I M) (K : VF) :
    IsClosed {x | K x = 0 ∧ LeviCivita g K x = 0} := by
  have a : Continuous (fun x => (⟨x, K x⟩ : TangentBundle I M)) := K.contMDiff.continuous
  have b := (contMDiff_zeroSection (IB := I) (n := ∞) (F := E) ℝ
    (TangentSpace I : M → Type _)).continuous
  have hK := K.contMDiff.contMDiffOn (s := univ)
  have c := (contMDiffOn_univ.mp (LeviCivita_section_contMDiffOn_univ g
    (σ := K) (by simpa using hK))).continuous
  have d := (contMDiff_zeroSection (IB := I) (n := ∞) (F := E →L[ℝ] E) ℝ
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)).continuous
  have closed := (isClosed_eq a b).inter (isClosed_eq c d)
  convert! closed using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, zeroSection, TotalSpace.mk_inj]

-- BEGIN READER zero_of_first_order
theorem zero_of_first_order [PreconnectedSpace M] {K : VF} (kill : lieDerivMetric g K = 0)
    (value : K o = 0) (first : LeviCivita g K o = 0) : K = 0 := by
  let Z := {x | K x = 0 ∧ LeviCivita g K x = 0}
  have openZ : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have near := local_zero kill hx.1 hx.2
    filter_upwards [eventually_eventually_nhds.mpr near] with y hy
    refine ⟨hy.self_of_nhds, ?_⟩
    have cov := (LeviCivita g).isCovariantDerivativeOnUniv
    exact (cov.congr_of_eventuallyEq (K.mdifferentiable y) (mdifferentiableAt_zeroSection ..)
      univ_mem hy).trans (cov.zero (mem_univ y))
  have all : Z = univ := IsClopen.eq_univ ⟨closed_data g K, openZ⟩ ⟨o, value, first⟩
  apply ContMDiffSection.ext
  intro y
  exact (show y ∈ Z by rw [all]; trivial).1
-- END READER zero_of_first_order

-- BEGIN READER determined
theorem determined [PreconnectedSpace M] {U V : VF}
    (hu : lieDerivMetric g U = 0) (hv : lieDerivMetric g V = 0)
    (value : U o = V o) (first : LeviCivita g U o = LeviCivita g V o) : U = V := by
  have kill : lieDerivMetric g (U + (-1 : ℝ) • V) = 0 := by
    funext x
    ext v w
    rw [lieDerivMetric_add_vectorField, lieDerivMetric_smul_vectorField, hu, hv]
    change (0 : ℝ) + -1 * 0 = 0
    ring
  have zero : (U + (-1 : ℝ) • V) o = 0 := by
    change U o + (-1 : ℝ) • V o = 0
    simp [value]
  have flat : LeviCivita g (U + (-1 : ℝ) • V) o = 0 := by
    have cov := (LeviCivita g).isCovariantDerivativeOnUniv
    change LeviCivita g ((U : ∀ x, TangentSpace I x) +
      (-1 : ℝ) • (V : ∀ x, TangentSpace I x)) o = 0
    have h : MDiffAt (T% ((-1 : ℝ) • (V : ∀ x, TangentSpace I x))) o :=
      ((-1 : ℝ) • V).mdifferentiable o
    rw [cov.add (U.mdifferentiable o) h (mem_univ o),
      cov.smul_const (-1) (V.mdifferentiable o) (mem_univ o), first]
    simp
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using zero_of_first_order kill zero flat)
-- END READER determined

end RicciFlow.Geometry.KillingGeodesic
