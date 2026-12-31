import { sql } from "drizzle-orm";
import { db } from "@/db";

/** 全新数据库首次启动时建表；结构与 schema.ts 一致，已存在则跳过 */
export async function ensureSchema() {
  await db.execute(sql.raw(`
    CREATE TABLE IF NOT EXISTS aerosol_frames (
      valid_time timestamptz PRIMARY KEY, source text NOT NULL, run text NOT NULL,
      flow bytea NOT NULL, surface bytea NOT NULL, aod bytea NOT NULL,
      burden jsonb NOT NULL, updated_at timestamptz NOT NULL DEFAULT now());
    CREATE TABLE IF NOT EXISTS wind_frames (
      valid_time timestamptz PRIMARY KEY, source text NOT NULL, run text NOT NULL,
      payload bytea NOT NULL, updated_at timestamptz NOT NULL DEFAULT now());
    CREATE TABLE IF NOT EXISTS ingest_runs (
      id serial PRIMARY KEY, started_at timestamptz NOT NULL DEFAULT now(),
      heartbeat_at timestamptz NOT NULL DEFAULT now(), finished_at timestamptz,
      status text NOT NULL, done integer NOT NULL DEFAULT 0, total integer NOT NULL DEFAULT 0, message text);
    CREATE TABLE IF NOT EXISTS aeronet_sites (
      site text PRIMARY KEY, lat double precision NOT NULL, lon double precision NOT NULL,
      elevation double precision, day text NOT NULL, aod500 double precision NOT NULL,
      aod550 double precision NOT NULL, angstrom double precision, level text NOT NULL DEFAULT 'lev15',
      fetched_at timestamptz NOT NULL DEFAULT now());
    ALTER TABLE aeronet_sites ADD COLUMN IF NOT EXISTS level text NOT NULL DEFAULT 'lev15';
    CREATE TABLE IF NOT EXISTS profile_cache (
      key text PRIMARY KEY, payload jsonb NOT NULL, created_at timestamptz NOT NULL DEFAULT now());
    CREATE TABLE IF NOT EXISTS saved_trajectories (
      id serial PRIMARY KEY, name text NOT NULL, lat double precision NOT NULL, lon double precision NOT NULL,
      start_time timestamptz NOT NULL, direction text NOT NULL, result jsonb NOT NULL,
      created_at timestamptz NOT NULL DEFAULT now());
  `));
}
