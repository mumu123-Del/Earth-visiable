"use client";

import { useId, type ReactNode } from "react";

export function Segmented<T extends string | number>({
  label, value, options, onChange, hideLabel,
}: {
  label: string;
  value: T;
  options: { value: T; label: string }[];
  onChange: (v: T) => void;
  hideLabel?: boolean;
}) {
  const id = useId();
  return (
    <fieldset className="flex min-w-0 items-center justify-between gap-3">
      <legend className="sr-only">{label}</legend>
      {!hideLabel && <span aria-hidden className="shrink-0 text-[13px] text-soft">{label}</span>}
      <div className="flex rounded-[5px] bg-wash p-[3px]">
        {options.map((o) => (
          <label
            key={String(o.value)}
            className="whitespace-nowrap rounded-[3px] px-2.5 py-1 text-[13px] leading-tight text-soft transition-colors hover:text-ink has-checked:bg-ink has-checked:text-white has-focus-visible:outline-2 has-focus-visible:outline-offset-1 has-focus-visible:outline-ink"
          >
            <input
              type="radio" name={id} className="sr-only" checked={o.value === value}
              onChange={() => onChange(o.value)}
            />
            {o.label}
          </label>
        ))}
      </div>
    </fieldset>
  );
}

export function Select<T extends string>({
  label, value, options, onChange,
}: {
  label: string;
  value: T;
  options: { value: T; label: string }[];
  onChange: (v: T) => void;
}) {
  return (
    <label className="flex items-center justify-between gap-3 text-[13px] text-soft">
      {label}
      <select
        value={value}
        onChange={(e) => onChange(e.target.value as T)}
        className="h-8 min-w-0 rounded-[5px] border border-line bg-panel px-2 text-[13px] text-ink hover:border-soft"
      >
        {options.map((o) => (
          <option key={o.value} value={o.value}>{o.label}</option>
        ))}
      </select>
    </label>
  );
}

/** 粒子尾迹形状的色标 */
export function Trail({ color, on = true }: { color: string; on?: boolean }) {
  return (
    <svg width="26" height="12" viewBox="0 0 26 12" aria-hidden className="shrink-0">
      {on ? (
        <path d="M1 9 C8 9 12 3 21 3.2 A2.8 2.8 0 1 1 21 8.8 C13 7.5 8 10 1 9Z" fill={color} />
      ) : (
        <path d="M1 9 C8 9 12 3 21 3.2 A2.8 2.8 0 1 1 21 8.8 C13 7.5 8 10 1 9Z" fill="none" stroke="#9aa7ac" />
      )}
    </svg>
  );
}

export function Section({ title, aside, children }: { title: string; aside?: ReactNode; children: ReactNode }) {
  return (
    <section className="border-t border-line px-4 py-4">
      <div className="mb-2.5 flex items-baseline justify-between gap-3">
        <h2 className="text-[15px] font-semibold">{title}</h2>
        {aside && <div className="text-[13px] text-soft">{aside}</div>}
      </div>
      {children}
    </section>
  );
}
