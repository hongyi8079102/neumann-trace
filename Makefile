.PHONY: manifest paper-table global certificates lean verify
manifest:
	sha256sum -c SHA256SUMS
paper-table:
	python3 check/witness.py
global:
	python3 -B check/finite_global.py
	python3 -B check/finite_cross.py
	python3 -B check/global_rows.py
	python3 -B check/global_cross.py
	python3 -B check/global_dual.py
certificates:
	bash verify.sh
lean:
	cd formal && lake env bash check.sh
verify: manifest paper-table global lean
