import Interval

-- Read this file in the same Lean environment as Interval.lean.
-- Check the hypotheses and compare the reported axioms with verification.txt.

-- EarlySign
#check WardShell.largeLogs
#print axioms WardShell.largeLogs
#check WardShell.earlyProduct
#print axioms WardShell.earlyProduct
#check WardShell.shapeEstimate
#print axioms WardShell.shapeEstimate

-- Descent
#check WardShell.earlyDelta
#print axioms WardShell.earlyDelta
#check WardShell.earlyDescent
#print axioms WardShell.earlyDescent

-- Middle
#check WardShell.midMagnitude
#print axioms WardShell.midMagnitude
#check WardShell.bridgeNegative
#print axioms WardShell.bridgeNegative

-- Join
#check WardShell.staysPastLog
#print axioms WardShell.staysPastLog
#check WardShell.joinEarly
#print axioms WardShell.joinEarly

-- Entry
#check WardShell.energyGap
#print axioms WardShell.energyGap
#check WardShell.initialScale
#print axioms WardShell.initialScale
#check WardShell.endScale
#print axioms WardShell.endScale

-- Barrier
#check WardShell.startBarrier
#print axioms WardShell.startBarrier

-- Connected
#check WardShell.thresholdStep
#print axioms WardShell.thresholdStep
#check WardShell.fromThresholds
#print axioms WardShell.fromThresholds
#check WardShell.smallFromCut
#print axioms WardShell.smallFromCut

-- Units
#check WardShell.scaledValues
#print axioms WardShell.scaledValues
#check WardShell.unitUpdate
#print axioms WardShell.unitUpdate
#check WardShell.unitStep
#print axioms WardShell.unitStep
#check WardShell.unitSandwich
#print axioms WardShell.unitSandwich
#check WardShell.scaledScore
#print axioms WardShell.scaledScore

-- Prefix
#check WardShell.cubeLog
#print axioms WardShell.cubeLog
#check WardShell.unitFalls
#print axioms WardShell.unitFalls
#check WardShell.prefixMin
#print axioms WardShell.prefixMin
#check WardShell.simpleCap
#print axioms WardShell.simpleCap
#check WardShell.prefixMax
#print axioms WardShell.prefixMax
#check WardShell.longGain
#print axioms WardShell.longGain

-- Delay
#check WardShell.scaleSpeed
#print axioms WardShell.scaleSpeed
#check WardShell.shortGain
#print axioms WardShell.shortGain
#check WardShell.shortLoss
#print axioms WardShell.shortLoss
#check WardShell.necessaryDelay
#print axioms WardShell.necessaryDelay

-- Gain
#check WardShell.windowProduct
#print axioms WardShell.windowProduct
#check WardShell.gainEnough
#print axioms WardShell.gainEnough

-- Interval
#check WardShell.prefixHalf
#print axioms WardShell.prefixHalf
#check WardShell.prefixBeyond
#print axioms WardShell.prefixBeyond
#check WardShell.sufficientDelay
#print axioms WardShell.sufficientDelay
#check WardShell.largeConnected
#print axioms WardShell.largeConnected
#check WardShell.noReentry
#print axioms WardShell.noReentry
