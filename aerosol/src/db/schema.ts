import {
  customType,
  doublePrecision,
  integer,
  jsonb,
  pgTable,
  serial,
  text,
  timestamp,
} from "drizzle-orm/pg-core";

const bytea = customType<{ data: Buffer; driverData: Buffer }>({
  dataType() {
    return "bytea";
  },
});

/** GEOS-FP tavg3_2d_aer_Nx：每 3 小时一帧，全部为 gzip 压缩的量化格点 */
export const aerosolFrames = pgTable("aerosol_frames", {
  validTime: timestamp("valid_time", { withTimezone: true }).primaryKey(),
  source: text("source").notNull(), // analysis | forecast
  run: text("run").notNull(),
  /** 柱质量 (uint8 对数) + 质量加权输送速度 (int8) */
  flow: bytea("flow").notNull(),
  /** 近地面 PM2.5 分物种浓度 (uint8 对数) */
  surface: bytea("surface").notNull(),
  /** 550 nm 总光学厚度 (uint8 对数) */
  aod: bytea("aod").notNull(),
  /** 各物种全球总量，单位 Tg */
  burden: jsonb("burden").$type<number[]>().notNull(),
  updatedAt: timestamp("updated_at", { withTimezone: true }).notNull().defaultNow(),
});

/** GEOS-FP inst3_3d_asm_Np：u / v / omega，8 个气压层 + 地面气压 */
export const windFrames = pgTable("wind_frames", {
  validTime: timestamp("valid_time", { withTimezone: true }).primaryKey(),
  source: text("source").notNull(),
  run: text("run").notNull(),
  payload: bytea("payload").notNull(),
  updatedAt: timestamp("updated_at", { withTimezone: true }).notNull().defaultNow(),
});

export const ingestRuns = pgTable("ingest_runs", {
  id: serial("id").primaryKey(),
  startedAt: timestamp("started_at", { withTimezone: true }).notNull().defaultNow(),
  heartbeatAt: timestamp("heartbeat_at", { withTimezone: true }).notNull().defaultNow(),
  finishedAt: timestamp("finished_at", { withTimezone: true }),
  status: text("status").notNull(), // running | ok | error
  done: integer("done").notNull().default(0),
  total: integer("total").notNull().default(0),
  message: text("message"),
});

export const aeronetSites = pgTable("aeronet_sites", {
  site: text("site").primaryKey(),
  lat: doublePrecision("lat").notNull(),
  lon: doublePrecision("lon").notNull(),
  elevation: doublePrecision("elevation"),
  day: text("day").notNull(), // YYYY-MM-DD (UTC)
  aod500: doublePrecision("aod500").notNull(),
  aod550: doublePrecision("aod550").notNull(),
  angstrom: doublePrecision("angstrom"),
  /** AERONET V3 数据质量等级：lev20（最终校准、质检）或 lev15（云剔除） */
  level: text("level").notNull().default("lev15"),
  fetchedAt: timestamp("fetched_at", { withTimezone: true }).notNull().defaultNow(),
});

export const profileCache = pgTable("profile_cache", {
  key: text("key").primaryKey(),
  payload: jsonb("payload").notNull(),
  createdAt: timestamp("created_at", { withTimezone: true }).notNull().defaultNow(),
});

export const savedTrajectories = pgTable("saved_trajectories", {
  id: serial("id").primaryKey(),
  name: text("name").notNull(),
  lat: doublePrecision("lat").notNull(),
  lon: doublePrecision("lon").notNull(),
  startTime: timestamp("start_time", { withTimezone: true }).notNull(),
  direction: text("direction").notNull(),
  result: jsonb("result").notNull(),
  createdAt: timestamp("created_at", { withTimezone: true }).notNull().defaultNow(),
});
