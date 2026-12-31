import type { Metadata, Viewport } from "next";
import type { ReactNode } from "react";
import "@fontsource-variable/archivo";
import "@fontsource-variable/noto-sans-sc";
import "./globals.css";

export const metadata: Metadata = {
  title: "气溶胶粒子路径 · NASA GEOS-FP",
  description: "基于 NASA GEOS-FP 与 AERONET，查看沙尘、海盐、黑碳、有机碳、棕碳、硫酸盐、硝酸盐粒子的全球输送路径，并追溯任意地点的粒子来源。",
};

export const viewport: Viewport = { themeColor: "#f2f4f4" };

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="zh-CN">
      <body>{children}</body>
    </html>
  );
}
