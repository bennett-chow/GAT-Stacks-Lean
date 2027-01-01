import IndexTheory.Geometry.EtaEven3

/-!
# The eta invariant is real

`spectralEtaZero lam = mellin (signedHeatTrace lam) (1/2) / Γ(1/2)`; the signed heat trace is real, the
Mellin kernel `t^(−1/2)` is real on `(0, ∞)` and `Γ(1/2)` is real, so the eta invariant (and the reduced
eta invariant) has imaginary part `0`.
-/

noncomputable section

open Set MeasureTheory

namespace IndexTheory

namespace SpectralEta

variable {ι : Type*}

theorem signedHeatTrace_eq_ofReal (lam : ι → ℝ) (t : ℝ) :
    signedHeatTrace lam t = ((∑' i, lam i * Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ) := by
  rw [signedHeatTrace, Complex.ofReal_tsum]
  push_cast
  rfl

/-- **The eta invariant is real.** -/
theorem spectralEtaZero_im (lam : ι → ℝ) : (spectralEtaZero lam).im = 0 := by
  set F : ℝ → ℝ := fun t => ∑' i, lam i * Real.exp (-(lam i ^ 2) * t) with hF
  have hm : mellin (signedHeatTrace lam) ((0 + 1) / 2) =
      ((∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) / 2 - 1) * F t : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [smul_eq_mul]
    rw [signedHeatTrace_eq_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht),
      show ((0 : ℂ) + 1) / 2 - 1 = (((1 : ℝ) / 2 - 1 : ℝ) : ℂ) by push_cast; ring]
  have hg : Complex.Gamma ((0 + 1) / 2) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    ring_nf
  rw [spectralEtaZero, spectralEtaMellin, hm, hg, ← Complex.ofReal_div, Complex.ofReal_im]

/-- The reduced eta invariant is real. -/
theorem reducedSpectralEtaZero_im (lam : ι → ℝ) : (reducedSpectralEtaZero lam).im = 0 := by
  have h : spectralEtaZero lam = ((spectralEtaZero lam).re : ℂ) :=
    Complex.ext (by simp) (by simp [spectralEtaZero_im])
  rw [reducedSpectralEtaZero, h]
  simp

end SpectralEta

section Manifold

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **The even eta invariant of a closed oriented Riemannian three-manifold is real.** -/
theorem etaEven_im (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (etaEven g o).im = 0 :=
  SpectralEta.spectralEtaZero_im _

theorem reducedEtaEven_im (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (reducedEtaEven g o).im = 0 :=
  SpectralEta.reducedSpectralEtaZero_im _

/-- The even eta invariant as a real number. -/
def etaEvenReal (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : ℝ :=
  (etaEven g o).re

theorem etaEvenReal_coe (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ((etaEvenReal g o : ℝ) : ℂ) = etaEven g o :=
  Complex.ext (by simp [etaEvenReal]) (by simp [etaEven_im])

/-- The reduced even eta invariant as a real number. -/
def reducedEtaEvenReal (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : ℝ :=
  (reducedEtaEven g o).re

theorem reducedEtaEvenReal_coe (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ((reducedEtaEvenReal g o : ℝ) : ℂ) = reducedEtaEven g o :=
  Complex.ext (by simp [reducedEtaEvenReal]) (by simp [reducedEtaEven_im])

/-- `η̄ = (η + h)/2` in real form. -/
theorem reducedEtaEvenReal_eq (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    reducedEtaEvenReal g o = (etaEvenReal g o + kernelDimEven g o) / 2 := by
  have h : ((reducedEtaEvenReal g o : ℝ) : ℂ) = (((etaEvenReal g o + kernelDimEven g o) / 2 : ℝ) : ℂ) := by
    rw [reducedEtaEvenReal_coe]
    push_cast
    rw [etaEvenReal_coe]
    rfl
  exact_mod_cast h

end Manifold

end IndexTheory
