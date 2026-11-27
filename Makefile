.PHONY: all check test

all: retention check

retention: retention.cpp
	$(CXX) -std=c++20 -O3 -Wall -Wextra -Werror $< -o $@

check:
	lake build window-check

test: all
	python3 test_replay.py
	lake env lean --run test_live_roots.lean
