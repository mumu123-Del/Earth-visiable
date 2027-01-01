"""Screenshot the interactive plotly HTML to verify it renders."""
import asyncio
from playwright.async_api import async_playwright

HTML = "file:///home/z/my-project/download/vortex_model/figures/vortex_3d_interactive.html"
OUT = "/home/z/my-project/scripts/interactive_check.png"


async def main():
    async with async_playwright() as p:
        browser = await p.chromium.launch()
        page = await browser.new_page(viewport={"width": 1250, "height": 1000})
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.on("console", lambda m: errors.append(m.text)
                if m.type == "error" else None)
        await page.goto(HTML, wait_until="load", timeout=60000)
        await page.wait_for_timeout(9000)   # let WebGL meshing finish
        await page.screenshot(path=OUT)
        await browser.close()
        print("JS errors:", errors[:5] if errors else "none")
        print("saved", OUT)


asyncio.run(main())
