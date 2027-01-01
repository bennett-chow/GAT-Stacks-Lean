/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarFrame

/-! # Local polar coordinates as smooth maps to the native Schwarzschild manifold -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild.Polar

abbrev Coordinates := EuclideanSpace ℝ (Fin 5)
def coordinate (i : Fin 5) : Coordinates →L[ℝ] ℝ := EuclideanSpace.proj i

def regular (m : ℝ) : Opens Coordinates := ⟨{w | m < coordinate 0 w ∧ 0 < 1 - coordinate 2 w ^ 2},
  (isOpen_lt continuous_const (coordinate 0).continuous).inter
  (isOpen_lt (continuous_const (y := (0 : ℝ)))
    (show Continuous (fun w : Coordinates => 1 - coordinate 2 w ^ 2) by fun_prop))⟩

/-- Euclidean bolt-plane radius corresponding to the Schwarzschild area radius. -/
def rho (m r : ℝ) : ℝ := Real.sqrt (4 * m * (r - m))

theorem rho_pos {m r : ℝ} (hm : 0 < m) (hr : m < r) : 0 < rho m r :=
  Real.sqrt_pos.mpr (by positivity)

theorem rho_sq {m r : ℝ} (hm : 0 < m) (hr : m < r) : rho m r ^ 2 = 4 * m * (r - m) :=
  Real.sq_sqrt (by positivity)

theorem hasDerivAt_rho {m r : ℝ} (hm : 0 < m) (hr : m < r) :
    HasDerivAt (rho m) (2 * m / rho m r) r := by
  have h := (((hasDerivAt_id r).sub_const m).const_mul (4 * m)).sqrt
    (by positivity : (4 * m * (id r - m)) ≠ 0)
  convert h using 1
  · rfl
  · dsimp [rho]; ring

def planeMap (m : ℝ) (w : Coordinates) : E2 :=
  rho m (coordinate 0 w) • circle (coordinate 1 w / (2 * m))

def directionMap (w : Coordinates) := spherical (coordinate 2 w) (coordinate 3 w)

def polarMap (w : Coordinates) : E3 := Real.exp (coordinate 4 w) • directionMap w

def ambientMap (m : ℝ) (w : Coordinates) : Model := WithLp.toLp 2 (planeMap m w,polarMap w)

theorem directionMap_norm {m : ℝ} {w : Coordinates} (hw : w ∈ regular m) :
    ‖directionMap w‖ = 1 := by
  have h := (spherical_frame hw.2 (coordinate 3 w)).1
  rw [real_inner_self_eq_norm_sq] at h
  change ‖spherical _ _‖ = 1
  nlinarith [norm_nonneg (spherical (coordinate 2 w) (coordinate 3 w))]

theorem ambientMap_mem {m : ℝ} {w : Coordinates} (hw : w ∈ regular m) :
    ambientMap m w ∈ chartDomain := by
  change 0 < polarSq _
  rw [polarSq_eq]
  change 0 < ‖Real.exp (coordinate 4 w) • directionMap w‖ ^ 2
  rw [norm_smul,directionMap_norm hw,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_one]
  exact sq_pos_of_pos (Real.exp_pos _)

def chartMap (m : ℝ) (w : regular m) : chartDomain := ⟨ambientMap m w.val,ambientMap_mem w.property⟩

theorem polar_radius {m : ℝ} (hm : 0 < m) (w : regular m) :
    cartRadius m (chartMap m w).val = coordinate 0 w.val := by
  have h := (circle_frame (coordinate 1 w.val / (2 * m))).1
  rw [real_inner_self_eq_norm_sq] at h
  rw [cartRadius_eq]
  change m + ‖rho m (coordinate 0 w.val) • circle _‖ ^ 2 / (4 * m) = _
  rw [norm_smul,mul_pow,h,Real.norm_eq_abs,sq_abs,rho_sq hm w.property.1]
  field_simp; ring

theorem contDiffOn_planeMap {m : ℝ} (hm : 0 < m) : ContDiffOn ℝ ∞ (planeMap m) (regular m) := by
  have hρ : ContDiffOn ℝ ∞ (fun w : Coordinates => rho m (coordinate 0 w)) (regular m) := by
    unfold rho
    apply ContDiffOn.sqrt
    · fun_prop
    · intro z hz
      have h : m < coordinate 0 z := hz.1
      positivity
  exact hρ.smul (contDiff_circle.contDiffOn.comp ((coordinate 1).contDiff.contDiffOn.div_const _)
    (mapsTo_univ _ _))

theorem contDiffOn_directionMap (m : ℝ) : ContDiffOn ℝ ∞ directionMap (regular m) := by
  have hlat : ContDiffOn ℝ ∞ (fun w : Coordinates => latitudeFactor (coordinate 2 w)) (regular m) :=
    (contDiffOn_const.sub ((coordinate 2).contDiff.contDiffOn.pow 2)).sqrt
      (fun z hz => hz.2.ne')
  exact (hlat.smul (contDiff_horizontal.comp (coordinate 3).contDiff).contDiffOn).add
    ((coordinate 2).contDiff.contDiffOn.smul contDiffOn_const)

theorem contDiffOn_ambientMap {m : ℝ} (hm : 0 < m) :
    ContDiffOn ℝ ∞ (ambientMap m) (regular m) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E2 E3).symm
  apply L.contDiff.contDiffOn.comp _ (mapsTo_univ _ _)
  exact (contDiffOn_planeMap hm).prodMk
    (((Real.contDiff_exp.comp (coordinate 4).contDiff).contDiffOn).smul (contDiffOn_directionMap m))

theorem contMDiff_chartMap {m : ℝ} (hm : 0 < m) :
    ContMDiff 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) ∞ (chartMap m) := by
  apply (ContMDiff.subtypeVal_comp_iff chartDomain _).mp
  exact (contDiffOn_ambientMap hm).contMDiffOn.comp_contMDiff (contMDiff_subtype_val
    (U := regular m)) (fun w => w.property)

end DifferentialGeometry.Schwarzschild.Polar
