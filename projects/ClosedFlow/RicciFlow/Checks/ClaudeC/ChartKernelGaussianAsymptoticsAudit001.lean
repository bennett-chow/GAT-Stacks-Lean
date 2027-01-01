/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelGaussianAsymptotics

/-! # Audit: small-time Gaussian asymptotics at the base point over two children

Axiom closure of `chartKernelGaussianAsymptotics_of_children` and its proved lemmas. The
children `ChartKernelPointwiseGaussianStatement` and `SmallBallGaussianVolumeStatement` are
hypotheses of the theorem, not axioms.
-/

open RicciFlow.Bamler.Structure

#print axioms chartKernelGaussianAsymptotics_of_children
#print axioms setIntegral_le_setIntegral_withDensity
#print axioms le_of_abs_log_le
#print axioms three_quarters_le_integral_gaussProfile_ball
#print axioms three_quarters_le_gaussianHeatMeasure_ball
#print axioms gaussTruncMoment_eq
#print axioms gaussianHeatMeasure_one_eq
