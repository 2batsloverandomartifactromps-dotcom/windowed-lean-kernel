.PHONY: all prepare check test

all: retention check

retention: retention.cpp
	$(CXX) -std=c++20 -O3 -Wall -Wextra -Werror $< -o $@

prepare:
	python3 prepare-kernel.py

check: prepare
	lake build window-check window-graph

test: all
	python3 -B test_replay.py
	python3 -B test_incremental.py
	python3 -B test_module_graph.py
	lake env lean --run test_live_roots.lean
	timeout 60s lake env lean --run test_shared_expr.lean 32768 32768
