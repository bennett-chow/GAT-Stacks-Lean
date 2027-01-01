/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticLiYau

/-! # Cancelling the Li--Yau spatial drift before taking an orbifold maximum

For a positive heat solution u the log-gradient drift on Q disappears from the
evolution of uQ. This identity is local, and uses no geometric data at infinity.
-/
open Bundle Filter Set Real Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.Parabolic.Energy DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold I₄ ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem laplacian_gap_product (g : SmoothRiemannianMetric I₄ M)
    {u q : M → ℝ} (hu : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ u) (hq : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ q)
    (τ : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => u y*(τ*q y-2)) x =
      (τ*q x-2)*laplacian (LeviCivita g) g u x +
      τ*u x*laplacian (LeviCivita g) g q x +
      2*τ*g.inner x (gradientFun g u x) (gradientFun g q x) := by
  let L := laplacian (LeviCivita g) g
  let v : M → ℝ := fun y => τ*q y-2
  have hτ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (τ • q) := contMDiff_const.mul hq
  have hv : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ v := hτ.sub contMDiff_const
  have hg : gradientFun g v x = τ • gradientFun g q x := by
    have hh := gradientFun_sub g (hτ.mdifferentiableAt (x := x) (by simp))
      (mdifferentiableAt_const (c := (2:ℝ)))
    change gradientFun g (fun y => (τ • q) y - 2) x = _
    rw [hh,gradientFun_const,sub_zero,
      gradientFun_const_smul g τ (hq.mdifferentiableAt (by simp))]
  have hl : L v x = τ * L q x := by
    exact (laplacian_sub_const (LeviCivita g) g (f := τ • q) 2
      (fun _ => hτ.mdifferentiableAt (by simp)) x).trans (laplacian_smul_at _ g τ
      (Eventually.of_forall fun _ => hq.mdifferentiableAt (by simp)) (gradientFun_mdiffAt g hq x))
  have hprod := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall fun y => hu.mdifferentiableAt (x := y) (by simp))
    (Eventually.of_forall fun y => hv.mdifferentiableAt (x := y) (by simp))
    (gradientFun_mdiffAt g hu x) (gradientFun_mdiffAt g hv x)
  change L (fun y => u y*v y) x = _
  change L (fun y => u y*v y) x = u x*L v x+v x*L u x+
    2*g.inner x (gradientFun g u x) (gradientFun g v x) at hprod
  rw [hprod,hl,hg]
  simp only [map_smul,smul_eq_mul]
  dsimp only [v,L]
  ring

omit [SigmaCompactSpace M] in
/-- The heat-weighted Li--Yau gap in four dimensions is a subsolution wherever
it is positive. All differentiations occur on the smooth local uniformizer. -/
theorem heatWeighted_liYau_subcaloric_on_pos (g : SmoothRiemannianMetric I₄ M)
    (hRic : ∀ x (v w : TangentSpace I₄ x), ricciTensor g x v w = 0)
    {D : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOnStationary D g u)
    (hpos : ∀ t ∈ D.carrier, ∀ x, 0 < u t x) (a t : ℝ) (ht : t ∈ D.regular)
    (ha : a < t) (x : M) :
    let q := liYauQuantity g (fun r y => log (u r y))
    let w := fun r y => u r y*((r-a)*q r y-2)
    0 < w t x → deriv (fun r => w r x) t ≤ laplacian (LeviCivita g) g (w t) x := by
  let q := liYauQuantity g (fun r y => log (u r y))
  let w := fun r y => u r y*((r-a)*q r y-2)
  change 0 < w t x → _
  intro hw
  have Hp := hpos t (D.regular_subset ht) x
  have hqs := liYauQuantity_contMDiff g u hu.jointSmooth hu.sliceSmooth hpos
  have hat (s : ℝ) (hs : s ∈ D.regular) (z : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I₄) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => q p.1 p.2) (s,z) :=
    hqs.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hs,mem_univ z⟩)
  have hq (s : ℝ) (hs : s ∈ D.regular) : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (q s) :=
    fun z => (hat s hs z).comp (x := z) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hqt : DifferentiableAt ℝ (fun r => q r x) t := by
    have hh := (hat t ht x).comp (x := t) (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact MDifferentiableAt.differentiableAt (hh.mdifferentiableAt (by simp))
  let L := laplacian (LeviCivita g) g
  have hd (s : ℝ) (hs : s ∈ D.regular) (z : M) : HasDerivAt (fun r => u r z) (L (u s) z) s := by
    have hh := hu.equation s hs z
    simp only [zero_mul,add_zero] at hh
    exact hh
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  have hev := liYauQuantity_evolution_inequality (D := D) g (K := 0) le_rfl
    (fun z v => by rw [hRic]; simp) u hu.jointSmooth hu.sliceSmooth
    (fun s hs => Moser.contMDiff_log_of_pos_slice (hu.sliceSmooth s hs) (hpos s hs)) hpos
    (fun s hs z => by
      have hh := hd s hs z
      dsimp only [L] at hh
      rwa [laplacian_levi_eq g (hu.sliceSmooth s (D.regular_subset hs))] at hh)
    hq ht x
  have hus := hu.sliceSmooth t (D.regular_subset ht)
  simp only [mul_zero,zero_mul,add_zero] at hev
  change deriv (fun s => q s x) t - ΔG g ⟨q t,hq t ht⟩ x ≤
    2*g.inner x (gradientFun g (fun y => log (u t y)) x) (gradientFun g (q t) x) -
    (2/(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ))*(q t x)^2 at hev
  rw [← laplacian_levi_eq g (hq t ht),gradientFun_log g (hus.mdifferentiableAt (by simp)) Hp] at hev
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat,map_smul,smul_apply,smul_eq_mul] at hev
  have hscaled := mul_le_mul_of_nonneg_left hev (mul_nonneg (sub_nonneg.mpr ha.le) Hp.le)
  have hc : (t-a)*u t x*(2*((u t x)⁻¹*g.inner x (gradientFun g (u t) x)
      (gradientFun g (q t) x))) =
      2*(t-a)*g.inner x (gradientFun g (u t) x) (gradientFun g (q t) x) := by
    field_simp
  have hgap : 0 < (t-a)*q t x-2 := (mul_pos_iff_of_pos_left Hp).1 hw
  have hqpos : 0 < q t x := pos_of_mul_pos_right (by linarith : 0 < (t-a)*q t x)
    (sub_nonneg.mpr ha.le)
  have hr := mul_nonneg (mul_nonneg Hp.le hqpos.le) hgap.le
  change deriv (fun r => w r x) t ≤ L (w t) x
  have hwd := (hd t ht x).mul ((((hasDerivAt_id t).sub_const a).mul hqt.hasDerivAt).sub_const 2)
  change HasDerivAt (fun r => w r x) _ t at hwd
  rw [hwd.deriv,show L (w t) x = _ from laplacian_gap_product g hus (hq t ht) (t-a) x]
  dsimp only [L] at *
  simp only [Pi.mul_apply,id_eq,one_mul]
  nlinarith only [hscaled,hc,hr]

end
end BryantBlueprint.SphericalEnd
