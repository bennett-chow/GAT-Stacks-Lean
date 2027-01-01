/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.Dirichlet
import RicciFlow.CheegerNaber2015.PoissonHessian.Bochner
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciCutoffGap

/-! # Hessian energy of a bounded Poisson solution on the unit ball -/

noncomputable section

open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PoissonHessian

open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Analysis

def ballEnergyFactor (n : ℕ) : ℝ :=
  let D := ricciCutoffGapBound n
  (D / 2 + ((n - 1 : ℕ) : ℝ) + 1 / 2) * (2 * D + 1) + (1 + D / 2)

theorem ballEnergyFactor_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ ballEnergyFactor n := by
  have hD := (ricci_cutoff_gap_bound_pos hn).le
  unfold ballEnergyFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

theorem unit_hessian_energy_le {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (hRic : ricciBoundedBelowOn g (riemannianBallOf g p 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianBallOf g p 2))
    (habs : ∀ x ∈ riemannianBallOf g p 2, |u x| ≤ 1)
    (hΔ : ∀ x ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g u x| ≤ 1) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x in riemannianBallOf g p 1, normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤
      ballEnergyFactor (Module.finrank ℝ E) * μ.real (riemannianClosedBallOf g p (7 / 4)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let κ := ((n-1 : ℕ) : ℝ)
  let D := ricciCutoffGapBound n
  let B := riemannianBallOf g p 1
  let U := riemannianBallOf g p 2
  let K := riemannianClosedBallOf g p (3/2)
  let L := riemannianClosedBallOf g p (7/4)
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hL : IsCompact L := hg.closedEBall_isCompact _ _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hKL : K ⊆ L := riemannianClosedBallOf_mono _ _ (by norm_num)
  have hLU : L ⊆ U := by
    intro x hx
    change riemannianEDistOf g p x ≤ ENNReal.ofReal (7/4) at hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 7/4)).mpr
      (by norm_num : (7/4:ℝ)<2))
  have hBK : B ⊆ K := by
    intro x hx
    change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)≤3/2))
  have hD : 0 ≤ D := (ricci_cutoff_gap_bound_pos (by omega : 0<n)).le
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  obtain ⟨χ,hχ,_,hsχ,hχrng,hχ1,hχg,hχΔ⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn p (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (1:ℝ)<2) le_rfl hRic
  obtain ⟨η,hη,_,hsη,hηrng,hη1,_,hηΔ⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn p (by norm_num : (0:ℝ) ≤ 3/2)
      (by norm_num : (3/2:ℝ)<2) le_rfl hRic
  have hsχ' : tsupport χ ⊆ K := by convert hsχ using 1; norm_num [K]
  have hsη' : tsupport η ⊆ L := by convert hsη using 1; norm_num [L]
  have hχg' (x : M) : normGradSqFun g χ x ≤ D := by
    simpa only [show (2-(1:ℝ))^2 = 1 by norm_num, div_one] using hχg x
  have hχΔ' (x : M) : |ΔG g ⟨χ,hχ⟩ x| ≤ D := by
    rw [← laplacian_levi_eq g hχ x]
    simpa only [show (2-(1:ℝ))^2 = 1 by norm_num, div_one] using hχΔ x
  have hηΔ' (x : M) : |ΔG g ⟨η,hη⟩ x| ≤ 4*D := by
    rw [← laplacian_levi_eq g hη x]
    apply (hηΔ x).trans_eq
    change D / (2 - 3/2)^2 = 4*D
    ring
  obtain ⟨w,hw,hwu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hL.isClosed hU hLU hu
  have hΔw (x : M) (hx : x ∈ L) : |ΔG g ⟨w,hw⟩ x| ≤ 1 := by
    rw [← laplacian_levi_eq g hw x,laplacian_congr_of_eventuallyEq (LeviCivita g) g
      hw.contMDiffAt (hu.contMDiffAt (hU.mem_nhds (hLU hx))) (hwu x hx)]
    exact hΔ x (hLU hx)
  have hwabs (x : M) (hx : x ∈ L) : |w x| ≤ 1 := by
    rw [(hwu x hx).self_of_nhds]; exact habs x (hLU hx)
  have hE := setIntegral_dirichlet_le (g := g) hw hη hK.measurableSet hL hsη' hηrng hη1
    (by positivity : 0≤4*D) (fun x _ => hηΔ' x) hwabs hΔw
  have hH := setIntegral_hessian_le_dirichlet (g := g) hw hχ hB.measurableSet hK hsχ' hχrng
    (fun {x} hx => hχ1 (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1 from
      (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le)) hκ
    (fun x hx => hRic x (hLU (hKL (hsχ' hx)))) (fun x _ => hχΔ' x) (fun x _ => hχg' x)
    (fun x hx => hΔw x (hKL hx))
  have hh (x : M) (hx : x ∈ B) : hessTensorAt g w x = hessTensorAt g u x := by
    ext v
    have he : v = vec2 (I := I) (v 0) (v 1) := by funext a; fin_cases a <;> rfl
    rw [he,hessTensorAt_apply,hessTensorAt_apply,hessFun_congr g (hwu x (hKL (hBK hx)))]
  change (∫ x in B, normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤ _
  rw [setIntegral_congr_fun hB.measurableSet (fun x hx =>
    congrArg (normSq0S g x 2) (hh x hx).symm)]
  apply hH.trans
  have hV : μ.real K ≤ μ.real L := measureReal_mono hKL hL.measure_lt_top.ne
  have hH0 : 0 ≤ D/2+κ+1/2 := by positivity
  have hV0 : 0 ≤ 1+D/2 := by positivity
  have hcombine := add_le_add (mul_le_mul_of_nonneg_left hE hH0) (mul_le_mul_of_nonneg_left hV hV0)
  apply hcombine.trans_eq
  change _ = ((D/2+κ+1/2)*(2*D+1) + (1+D/2))*μ.real L
  ring

end DifferentialGeometry.PoissonHessian
