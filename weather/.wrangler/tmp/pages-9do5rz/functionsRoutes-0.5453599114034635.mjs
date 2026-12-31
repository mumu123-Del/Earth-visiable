import { onRequest as __arco___path___js_onRequest } from "/home/user/weather/functions/arco/[[path]].js"

export const routes = [
    {
      routePath: "/arco/:path*",
      mountPath: "/arco",
      method: "",
      middlewares: [],
      modules: [__arco___path___js_onRequest],
    },
  ]