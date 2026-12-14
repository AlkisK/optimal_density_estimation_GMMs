#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake update
lake exe cache get
lake build GMM GMMHeat GMMReferences GMMTaylor GMMConcentration GMMGaussian GMMExtras GMMNode GMMGeometry GMMWindow GMMHermite GMMSearch GMMAdaptive GMMMain GMMLabels GMMSymbols GMMFullTree GMMFull GMMGuarantees GMMIID
lake env lean Audit.lean
