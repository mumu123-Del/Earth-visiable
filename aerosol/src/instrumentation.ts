/** 服务启动时建表并开始补齐数据，不必等第一位访客 */
export async function register() {
  if (process.env.NEXT_RUNTIME !== "nodejs") return;
  try {
    const { ensureSchema } = await import("@/db/bootstrap");
    await ensureSchema();
    const { ensureFresh } = await import("@/lib/server/ingest");
    await ensureFresh();
  } catch (e) {
    console.error("启动初始化失败", e);
  }
}
