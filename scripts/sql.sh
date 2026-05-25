#!/usr/bin/env bash
# Run SQL from stdin against a persistent DuckDB file; emit a single JSON line on stdout.
set -euo pipefail

DUCKDB="${DUCKDB_BIN:-$HOME/.duckdb/cli/latest/duckdb}"
DB_PATH="${SQL_DB_PATH:-$(dirname "$0")/db.duckdb}"

IFS= read -r sql
out=$("$DUCKDB" -json "$DB_PATH" <<<"$sql" | tr -d '\n')
echo "${out:-[]}"
